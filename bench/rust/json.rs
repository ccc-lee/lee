enum Json { Num(u64), Arr(Vec<Json>), Obj(Vec<(String, Json)>) }
fn gen(d: u64, i: u64) -> String {
    if d == 0 { return i.to_string(); }
    format!("{{\"a\": [{}, {}, {}], \"b\": {}}}", gen(d - 1, i + 1), gen(d - 1, i + 2), i, gen(d - 1, i * 3))
}
struct P<'a> { s: &'a [u8], i: usize }
impl P<'_> {
    fn peek(&self) -> u8 { *self.s.get(self.i).unwrap_or(&0) }
    fn ws(&mut self) { while self.peek() == b' ' { self.i += 1; } }
    fn value(&mut self) -> Json {
        self.ws();
        match self.peek() {
            b'[' => { self.i += 1; let mut v = Vec::new(); loop { v.push(self.value()); self.ws(); let c = self.peek(); self.i += 1; if c != b',' { break; } } Json::Arr(v) }
            b'{' => { self.i += 1; let mut v = Vec::new(); loop { self.ws(); self.i += 1; let st = self.i; while self.peek() != b'"' { self.i += 1; } let k = String::from_utf8(self.s[st..self.i].to_vec()).unwrap(); self.i += 1; self.ws(); self.i += 1; let x = self.value(); v.push((k, x)); self.ws(); let c = self.peek(); self.i += 1; if c != b',' { break; } } Json::Obj(v) }
            _ => { let mut n = 0; while self.peek().is_ascii_digit() { n = n * 10 + (self.peek() - b'0') as u64; self.i += 1; } Json::Num(n) }
        }
    }
}
fn total(j: &Json) -> u64 { match j { Json::Num(n) => *n, Json::Arr(v) => v.iter().map(total).sum(), Json::Obj(v) => v.iter().map(|kv| total(&kv.1)).sum() } }
fn main() { let t = gen(11, 1); let j = P { s: t.as_bytes(), i: 0 }.value(); println!("{} {}", t.chars().count(), total(&j)); }
