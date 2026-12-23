enum Tree { Leaf, Node(Box<Tree>, u64, Box<Tree>) }
fn make(n: u64) -> Tree { if n == 0 { Tree::Leaf } else { Tree::Node(Box::new(make(n - 1)), n - 1, Box::new(make(n - 1))) } }
fn sum(t: &Tree) -> u64 { match t { Tree::Leaf => 0, Tree::Node(l, v, r) => sum(l) + v + sum(r) } }
fn main() { let mut acc = 0; for _ in 0..10 { acc += sum(&make(20)); } println!("{acc}"); }
