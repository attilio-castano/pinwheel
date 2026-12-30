import Pinwheel.Collective.RetryIndex

/-! Search for positive witnesses only. The balanced search stays
inside a five-position interval in the moving coordinates. -/
namespace Pinwheel.Collective.Retry.Index

private def pack (a b c d e : Nat) :=
  a+64*(b+64*(c+64*(d+64*e)))

private def advance (x : Nat) (b fixed : Bool) (n : Nat) :=
  let next := fun q =>
    let z := hop q b
    if fixed then z else z%6
  let a := next (x%64)
  let v := next ((x >>> 6)%64)
  let c := next ((x >>> 12)%64)
  let d := next ((x >>> 18)%64)
  let e := next (x >>> 24)
  let inside := fun i => decide (n+i/6 ≤ i ∧ i < n+i/6+5)
  if !fixed || (inside a && inside v && inside c && inside d && inside e) then
    some (pack a v c d e)
  else none

private def goal (rank shift : Nat) :=
  let get := fun i => rank / i % 5 + shift
  pack (get 625) (get 125) (get 25) (get 5) (get 1)

def generate (fixed : Bool) : Nat := Id.run do
  let size := if fixed then 40 else 23
  let mut layer := #[(pack 0 1 2 3 4, 0)]
  let mut seen : Std.HashMap Nat Nat := ∅
  for n in [:size] do
    let mut next := #[]
    seen := ∅
    for (x,w) in layer do
      for b in [false,true] do
        let some y := advance x b fixed (n+1) | continue
        if seen.contains y then continue
        let z := 2*w+b.toNat
        seen := seen.insert y z
        next := next.push (y,z)
    layer := next
  let mut book := 0
  for i in [:3125] do
    let t := goal (3124-i) (if fixed then 48 else 0)
    book := (book <<< size) + seen.getD t 0
  return book

end Pinwheel.Collective.Retry.Index
