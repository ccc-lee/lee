fn qsort(xs: Vec<u64>) -> Vec<u64> {
    if xs.is_empty() { return xs; }
    let p = xs[0];
    let lo: Vec<u64> = xs[1..].iter().copied().filter(|&x| x < p).collect();
    let hi: Vec<u64> = xs[1..].iter().copied().filter(|&x| x >= p).collect();
    let mut r = qsort(lo); r.push(p); r.extend(qsort(hi)); r
}
fn main() {
    let mut s: u64 = 42; let mut xs = Vec::new();
    for _ in 0..300000 { s = (s * 1103515245 + 12345) % 2147483648; xs.push(s % 1000000); }
    xs.reverse();
    let ys = qsort(xs);
    let ok = ys.windows(2).all(|w| w[0] <= w[1]);
    println!("{} {} {}", ok, ys.len(), ys.iter().sum::<u64>());
}
