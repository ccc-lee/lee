-- Build and sum complete binary trees.
inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)

def make : Nat → Tree
  | 0 => .leaf
  | n + 1 => .node (make n) n (make n)

def sum : Tree → Nat
  | .leaf => 0
  | .node l v r => sum l + v + sum r

def loop (i acc : Nat) : Nat :=
  match i with
  | 0 => acc
  | i + 1 => loop i (acc + sum (make 20))

def main : IO Unit := IO.println (toString (loop 10 0))
