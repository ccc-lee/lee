fn main() {
    let mut acc = 0.0f64;
    for n in (0..1000000u64).rev() { acc += (n as f64).sqrt(); }
    println!("{acc}");
    let mut acc2 = 0.0f64;
    for n in (0..1000000u64).rev() {
        let x = n as f64 + 1.0;
        let mut y = 1.0f64;
        for _ in 0..8 { y = (y + x / y) / 2.0; }
        acc2 += y;
    }
    println!("{acc2}");
}
