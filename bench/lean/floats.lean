-- Floating point: a sum of square roots and a Newton iteration over a million numbers.
def sumRoots : Nat → Float → Float
  | 0, acc => acc
  | n + 1, acc => sumRoots n (acc + Float.sqrt n.toFloat)

def newton (x : Float) : Nat → Float → Float
  | 0, y => y
  | k + 1, y => newton x k ((y + x / y) / 2.0)

def newtons : Nat → Float → Float
  | 0, acc => acc
  | n + 1, acc => newtons n (acc + newton (n.toFloat + 1.0) 8 1.0)

def main : IO Unit := do
  IO.println (toString (sumRoots 1000000 0.0))
  IO.println (toString (newtons 1000000 0.0))
