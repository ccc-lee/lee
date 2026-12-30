-- Functional quicksort of 300000 pseudo-random numbers.
def rand (n seed : Nat) (acc : List Nat) : List Nat :=
  match n with
  | 0 => acc
  | n + 1 =>
    let s := (seed * 1103515245 + 12345) % 2147483648
    rand n s (s % 1000000 :: acc)

partial def qsort : List Nat → List Nat
  | [] => []
  | p :: xs => qsort (xs.filter (· < p)) ++ p :: qsort (xs.filter (· ≥ p))

def check : List Nat → Bool
  | a :: b :: rest => a ≤ b && check (b :: rest)
  | _ => true

def main : IO Unit := do
  let xs := qsort (rand 300000 42 [])
  IO.println (toString (check xs) ++ " " ++ toString xs.length ++ " " ++ toString (xs.foldl (· + ·) 0))
