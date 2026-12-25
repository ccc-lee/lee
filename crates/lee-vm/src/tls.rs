//! TLS for `IO.tlsConnect` and `IO.tlsListen` (rustls with the `ring`
//! provider). A TLS socket is used like a TCP one: `netSend`, `netRecv`,
//! `netPoll` and `netClose` work on it.

use rustls::pki_types::pem::PemObject;
use rustls::pki_types::{CertificateDer, PrivateKeyDer, ServerName};
use std::io::{Read, Write};
use std::net::TcpStream;
use std::sync::Arc;

pub type Client = rustls::StreamOwned<rustls::ClientConnection, TcpStream>;
pub type Server = rustls::StreamOwned<rustls::ServerConnection, TcpStream>;

fn err(e: impl std::fmt::Display) -> std::io::Error {
    std::io::Error::other(format!("TLS: {e}"))
}

/// The `ring` provider: deprecated only for lacking post-quantum key
/// exchange (aws-lc-rs has it, but needs a large C build).
#[allow(deprecated)]
fn provider() -> Arc<rustls::crypto::CryptoProvider> {
    Arc::new(rustls::crypto::ring::default_provider())
}

/// The roots a client trusts: the CA certificates in `ca_pem`, or (empty)
/// the Mozilla roots built in.
fn roots(ca_pem: &str) -> std::io::Result<rustls::RootCertStore> {
    let mut r = rustls::RootCertStore::empty();
    if ca_pem.trim().is_empty() {
        r.extend(webpki_roots::TLS_SERVER_ROOTS.iter().cloned());
    } else {
        for c in CertificateDer::pem_slice_iter(ca_pem.as_bytes()) {
            r.add(c.map_err(err)?).map_err(err)?;
        }
        if r.is_empty() {
            return Err(err("no certificate in the CA PEM"));
        }
    }
    Ok(r)
}

/// Connects over TCP and completes the handshake with `host` (checked
/// against its certificate).
/// `port` on `host`: each of its addresses is tried in turn.
pub fn connect(host: &str, port: u16, ca_pem: &str) -> std::io::Result<Client> {
    let cfg = rustls::ClientConfig::builder_with_provider(provider())
        .with_safe_default_protocol_versions()
        .map_err(err)?
        .with_root_certificates(roots(ca_pem)?)
        .with_no_client_auth();
    let name = ServerName::try_from(host.to_string()).map_err(err)?;
    let conn = rustls::ClientConnection::new(Arc::new(cfg), name).map_err(err)?;
    let tcp = TcpStream::connect((host, port))?;
    let mut s = rustls::StreamOwned::new(conn, tcp);
    while s.conn.is_handshaking() {
        s.conn.complete_io(&mut s.sock)?;
    }
    Ok(s)
}

#[cfg(test)]
fn connect_to(a: std::net::SocketAddr, host: &str, ca_pem: &str) -> std::io::Result<Client> {
    let cfg = rustls::ClientConfig::builder_with_provider(provider())
        .with_safe_default_protocol_versions()
        .map_err(err)?
        .with_root_certificates(roots(ca_pem)?)
        .with_no_client_auth();
    let name = ServerName::try_from(host.to_string()).map_err(err)?;
    let conn = rustls::ClientConnection::new(Arc::new(cfg), name).map_err(err)?;
    let mut s = rustls::StreamOwned::new(conn, TcpStream::connect(a)?);
    while s.conn.is_handshaking() {
        s.conn.complete_io(&mut s.sock)?;
    }
    Ok(s)
}

/// A server configuration from a certificate chain and a private key (PEM).
pub fn server_config(cert_pem: &str, key_pem: &str) -> std::io::Result<Arc<rustls::ServerConfig>> {
    let certs: Vec<CertificateDer<'static>> = CertificateDer::pem_slice_iter(cert_pem.as_bytes())
        .collect::<Result<_, _>>()
        .map_err(err)?;
    if certs.is_empty() {
        return Err(err("no certificate in the PEM"));
    }
    let key = PrivateKeyDer::from_pem_slice(key_pem.as_bytes()).map_err(err)?;
    let cfg = rustls::ServerConfig::builder_with_provider(provider())
        .with_safe_default_protocol_versions()
        .map_err(err)?
        .with_no_client_auth()
        .with_single_cert(certs, key)
        .map_err(err)?;
    Ok(Arc::new(cfg))
}

/// The server side of an accepted connection, after the handshake.
pub fn accept(cfg: &Arc<rustls::ServerConfig>, tcp: TcpStream) -> std::io::Result<Server> {
    let conn = rustls::ServerConnection::new(cfg.clone()).map_err(err)?;
    let mut s = rustls::StreamOwned::new(conn, tcp);
    while s.conn.is_handshaking() {
        s.conn.complete_io(&mut s.sock)?;
    }
    Ok(s)
}

/// Either side of a TLS connection.
pub enum Stream {
    Client(Box<Client>),
    Server(Box<Server>),
}

impl Stream {
    pub fn tcp(&self) -> &TcpStream {
        match self {
            Stream::Client(s) => &s.sock,
            Stream::Server(s) => &s.sock,
        }
    }

    pub fn send(&mut self, b: &[u8]) -> std::io::Result<()> {
        match self {
            Stream::Client(s) => s.write_all(b).and_then(|_| s.flush()),
            Stream::Server(s) => s.write_all(b).and_then(|_| s.flush()),
        }
    }

    /// Reads plaintext; 0 at the end of the stream (a close_notify or a
    /// TCP close).
    pub fn recv(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let r = match self {
            Stream::Client(s) => s.read(buf),
            Stream::Server(s) => s.read(buf),
        };
        match r {
            // A peer that closes TCP without close_notify: the end.
            Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => Ok(0),
            r => r,
        }
    }

    /// Whether plaintext is already decrypted and waiting.
    pub fn buffered(&mut self) -> bool {
        let st = match self {
            Stream::Client(s) => s.conn.process_new_packets(),
            Stream::Server(s) => s.conn.process_new_packets(),
        };
        st.map(|st| st.plaintext_bytes_to_read() > 0 || st.peer_has_closed())
            .unwrap_or(true)
    }

    /// Sends close_notify, then closes the TCP connection.
    pub fn close(&mut self) {
        match self {
            Stream::Client(s) => {
                s.conn.send_close_notify();
                let _ = s.conn.complete_io(&mut s.sock);
            }
            Stream::Server(s) => {
                s.conn.send_close_notify();
                let _ = s.conn.complete_io(&mut s.sock);
            }
        }
        let _ = self.tcp().shutdown(std::net::Shutdown::Both);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const CERT: &str = include_str!("../tests/tls/cert.pem");
    const KEY: &str = include_str!("../tests/tls/key.pem");

    /// A server thread and a client: the handshake (the client trusting the
    /// self-signed test certificate), data both ways, and close_notify.
    #[test]
    fn round_trip() {
        let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let a = l.local_addr().unwrap();
        let cfg = server_config(CERT, KEY).unwrap();
        let srv = std::thread::spawn(move || {
            let (tcp, _) = l.accept().unwrap();
            let mut s = Stream::Server(Box::new(accept(&cfg, tcp).unwrap()));
            let mut buf = [0u8; 64];
            let n = s.recv(&mut buf).unwrap();
            let mut reply = b"echo: ".to_vec();
            reply.extend_from_slice(&buf[..n]);
            s.send(&reply).unwrap();
            let end = s.recv(&mut buf).unwrap();
            s.close();
            end
        });
        let mut c = Stream::Client(Box::new(connect("localhost", a.port(), CERT).unwrap()));
        c.send(b"hi").unwrap();
        let mut buf = [0u8; 64];
        let n = c.recv(&mut buf).unwrap();
        assert_eq!(&buf[..n], b"echo: hi");
        c.close();
        assert_eq!(
            srv.join().unwrap(),
            0,
            "the server sees the end of the stream"
        );
    }

    /// The built-in roots do not trust the self-signed certificate, and a
    /// name it does not cover fails too.
    #[test]
    fn rejects_untrusted() {
        for (host, ca) in [("localhost", ""), ("example.com", CERT)] {
            let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
            let a = l.local_addr().unwrap();
            let cfg = server_config(CERT, KEY).unwrap();
            let srv = std::thread::spawn(move || {
                let (tcp, _) = l.accept().unwrap();
                accept(&cfg, tcp).is_err()
            });
            assert!(
                connect_to(a, host, ca).is_err(),
                "{host} with ca {:?}",
                !ca.is_empty()
            );
            assert!(srv.join().unwrap());
        }
    }
}
