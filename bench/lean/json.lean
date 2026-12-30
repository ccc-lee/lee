-- Parse a generated JSON document of about 2 MB and sum its numbers.
inductive Json where
  | num (n : Nat)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

partial def gen : Nat → Nat → String
  | 0, i => toString i
  | d + 1, i =>
    "{\"a\": [" ++ gen d (i + 1) ++ ", " ++ gen d (i + 2) ++ ", " ++ toString i ++
      "], \"b\": " ++ gen d (i * 3) ++ "}"

structure In where
  cs : Array Char
  pos : Nat
  deriving Inhabited

def In.peek (s : In) : Char := s.cs.getD s.pos '\x00'
def In.next (s : In) : In := ⟨s.cs, s.pos + 1⟩

partial def ws (s : In) : In := if s.peek == ' ' then ws s.next else s

partial def digits (s : In) (n : Nat) : Nat × In :=
  if s.peek.isDigit then digits s.next (10 * n + (s.peek.toNat - 48)) else (n, s)

partial def key (s : In) (acc : String) : String × In :=
  if s.peek == '"' then (acc, s.next) else key s.next (acc.push s.peek)

mutual
partial def value (s : In) : Json × In :=
  let s := ws s
  let c := s.peek
  if c == '[' then
    let (xs, s) := items s.next []
    (.arr xs, s)
  else if c == '{' then
    let (kvs, s) := fields s.next []
    (.obj kvs, s)
  else
    let (n, s) := digits s 0
    (.num n, s)

partial def items (s : In) (acc : List Json) : List Json × In :=
  let (v, s) := value s
  let s := ws s
  if s.peek == ',' then items s.next (v :: acc) else ((v :: acc).reverse, s.next)

partial def fields (s : In) (acc : List (String × Json)) : List (String × Json) × In :=
  let s := ws s
  let (k, s) := key s.next ""
  let s := ws s
  let (v, s) := value s.next
  let s := ws s
  if s.peek == ',' then fields s.next ((k, v) :: acc) else (((k, v) :: acc).reverse, s.next)
end

partial def total : Json → Nat
  | .num n => n
  | .arr xs => xs.foldl (fun a j => a + total j) 0
  | .obj kvs => kvs.foldl (fun a kv => a + total kv.2) 0

def main : IO Unit := do
  let text := gen 11 1
  let (j, _) := value ⟨text.toList.toArray, 0⟩
  IO.println (toString text.length ++ " " ++ toString (total j))
