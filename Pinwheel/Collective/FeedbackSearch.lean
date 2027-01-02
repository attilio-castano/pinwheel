import Pinwheel.Collective.FeedbackIndex

/-! Produce positive certificates by retaining one word for each
tuple of images. The search need not be trusted. The witness
library rechecks all proposed programs by kernel reduction. -/
namespace Pinwheel.Collective.Feedback.Index

private def pack (i j k l m : Nat) :=
  i + 64 * (j + 64 * (k + 64 * (l + 64 * m)))

private def move (x : Nat) (b : Bool) :=
  pack (hop (x%64) b) (hop ((x >>> 6)%64) b) (hop ((x >>> 12)%64) b)
    (hop ((x >>> 18)%64) b) (hop (x >>> 24) b)

private def targets (n add : Nat) :=
  let atPlace := fun k => (n / k + add) % 5
  pack (atPlace 625) (atPlace 125) (atPlace 25) (atPlace 5) (atPlace 1)

private def layer (previous : Array (Nat × Nat)) (force : Bool) :
    Array (Nat × Nat) × Std.HashMap Nat Nat := Id.run do
  let mut words := #[]
  let mut found := ∅
  for (q, w) in previous do
    for b in [false, true] do
      if force && !b then continue
      let r := move q b
      if found.contains r then continue
      let v := 2*w + b.toNat
      words := words.push (r, v)
      found := found.insert r v
  return (words, found)

def synthesize (width mask advance : Nat) : Nat := Id.run do
  let mut current := #[(pack 0 1 2 3 4, 0)]
  let mut found : Std.HashMap Nat Nat := ∅
  for i in [:width] do
    let (next, words) := layer current (mask.testBit (width-1-i))
    current := next
    found := words
  let mut combined := 0
  for i in [:3125] do
    let op := targets (3124-i) advance
    combined := (combined <<< width) + found.getD op 0
  return combined

def extract (table width a b c d e : Nat) :=
  table >>> (width * ((((a*5+b)*5+c)*5+d)*5+e)) % (2^width)

def Verified (table width mask add : Nat) : Prop :=
  ∀ a b c d e : Digit,
    let z := extract table width a.val b.val c.val d.val e.val
    z &&& mask = mask ∧
      path 0 width z = (a.val+add)%5 ∧ path 1 width z = (b.val+add)%5 ∧
      path 2 width z = (c.val+add)%5 ∧ path 3 width z = (d.val+add)%5 ∧
      path 4 width z = (e.val+add)%5
deriving Decidable

def find (table width : Nat) (f : Op) :=
  extract table width (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val

variable {table width maskBits add : Nat}

theorem Verified.lookup (ok : Verified table width maskBits add) (f : Op) :
    let z := find table width f
    z &&& maskBits = maskBits ∧ ∀ q : Digit,
      path q.val width z = ((f q).val + add)%5 := by
  obtain ⟨mask, a, b, c, d, e⟩ := ok (f 0) (f 1) (f 2) (f 3) (f 4)
  refine ⟨mask, fun q => ?_⟩
  have cases : ∀ i : Digit, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases cases q with rfl | rfl | rfl | rfl | rfl
  all_goals assumption

def Complete (n : Nat) : Prop :=
  ∀ f : Op, ∃ word : List Bool, word.length = n ∧
    ∀ q, run (phase q) word = phase (f q)

theorem complete (ok : Verified table width 0 0) : Complete width := by
  intro f
  refine ⟨digits width (find table width f), by simp, fun q => realizes ?_⟩
  simpa [Nat.mod_eq_of_lt (f q).isLt] using (ok.lookup f).2 q

def library (ok : Verified table 28 0x180f 1) : Library :=
  ⟨fun f => transmit (find table 28 f), fun f =>
    encodes (fixed (ok.lookup f).1) (fun q => realizes ((ok.lookup f).2 q))⟩

end Pinwheel.Collective.Feedback.Index
