-- map, filter and fold over a list of a million numbers.
def step (k : Nat) : Nat :=
  ((List.range 1000000).map (fun x => x * 3 + k)).filter (fun x => x % 2 == 0)
    |>.foldl (· + ·) 0

def loop (i acc : Nat) : Nat :=
  match i with
  | 0 => acc
  | i + 1 => loop i (acc + step i)

def main : IO Unit := IO.println (toString (loop 10 0))
