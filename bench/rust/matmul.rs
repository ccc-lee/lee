const N: usize = 400;

fn mk_mat(s: f64) -> Vec<f64> {
    (0..N * N).map(|i| (i % 7) as f64 * s).collect()
}

fn main() {
    let a = mk_mat(0.5);
    let b = mk_mat(0.25);
    let mut c = Vec::with_capacity(N * N);
    for i in 0..N {
        for j in 0..N {
            let mut acc = 0.0f64;
            for k in (0..N).rev() {
                acc += a[i * N + k] * b[k * N + j];
            }
            c.push(acc);
        }
    }
    println!("{}", c.iter().sum::<f64>());
}
