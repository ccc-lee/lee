-- Dense matrix product: two 400 × 400 matrices of Floats in FloatArrays
-- (row-major), 64 million multiply-adds; prints the sum of the product.
def n : Nat := 400

def mkMat (s : Float) : FloatArray := Id.run do
  let mut a : FloatArray := FloatArray.empty
  for i in List.range (n * n) do
    a := a.push (Float.ofNat (i % 7) * s)
  return a

def dot (a b : FloatArray) (i j : Nat) : Nat → Float → Float
  | 0, acc => acc
  | k + 1, acc => dot a b i j k (acc + a.get! (i * n + k) * b.get! (k * n + j))

def mul (a b : FloatArray) : FloatArray := Id.run do
  let mut c : FloatArray := FloatArray.empty
  for i in List.range n do
    for j in List.range n do
      c := c.push (dot a b i j n 0.0)
  return c

def main : IO Unit := do
  let c := mul (mkMat 0.5) (mkMat 0.25)
  IO.println (toString (c.foldl (fun (s x : Float) => s + x) 0.0))
