fn step(k: u64) -> u64 {
    let xs: Vec<u64> = (0..1000000).collect();
    let ys: Vec<u64> = xs.iter().map(|x| x * 3 + k).collect();
    let zs: Vec<u64> = ys.into_iter().filter(|x| x % 2 == 0).collect();
    zs.iter().sum()
}
fn main() { let mut acc = 0; for i in (0..10).rev() { acc += step(i); } println!("{acc}"); }
