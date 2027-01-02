import Pinwheel.Collective.CalendarClock

/-! The difference between stops is an unreferenced measurement of
the number of adjacent pairs. The other measurement is E relative
to the end of data. Both tolerate two ticks of reading error. -/
namespace Pinwheel.Collective.Feedback.Calendar

def pairs : Bool → List Bool → Nat
  | _, [] => 0
  | p, b::bs => (p && b).toNat + pairs b bs

namespace Counts

def near (radius : Nat) (observed truth : Int) :=
  truth-radius ≤ observed ∧ observed ≤ truth+radius
deriving Decidable

/-- x and y are the two stop timestamps on a common scale.
Their time origin is irrelevant. -/
def adjacent (x y : Int) := (x + 19 - y).toNat / 6

def tolerant (o x y : Int) : Counts :=
  let a := adjacent x y
  let u := y - o - 21 - (decide (0 < a)).toNat
  let r := (u+7).toNat / 12
  ⟨a+r, r, decide (u < 12*(r : Int)-2)⟩

def Consistent (z : Counts) (k : Nat) (o x y : Int) :=
  z.Valid k ∧ near 2 (x-o) z.dc ∧ near 2 (y-o) z.de ∧ near 2 (x-y) ((z.dc : Int)-z.de)
deriving Decidable

def checkTiming (k : Nat) (o x y : Int) :=
  let z := tolerant o x y
  if z.Consistent k o x y then some z else none

variable {z : Counts} {k : Nat} {o x y t : Int}

theorem partition (p : Bool) (xs : List Bool) :
    xs.count true = runs p xs + pairs p xs := by
  induction xs generalizing p
  · rfl
  rename_i b bs ih
  specialize ih b
  cases p <;> cases b <;> simp [pairs,runs,edge] at * <;> omega

theorem pairRead (ok : z.Valid k) (diff : near 2 (x-y) ((z.dc : Int)-z.de)) :
    adjacent x y = z.slots-z.starts := by
  obtain ⟨n,r,b⟩ := z
  cases b <;> by_cases h : r < n <;>
    simp [Valid,near,dc,de,adjacent,h] at ok diff ⊢ <;> omega

theorem referenceFree (xs : List Bool) (diff :
    near 2 (x-y) (((counts xs).dc : Int)-(counts xs).de)) :
    adjacent x y = pairs false xs := by
  rw [pairRead (valid xs) diff]
  simp [counts,partition false xs]

theorem correct (ok : z.Valid k)
    (diff : near 2 (x-y) ((z.dc : Int)-z.de)) (yc : near 2 (y-o) z.de) :
    tolerant o x y = z := by
  rw [tolerant,pairRead ok diff]
  obtain ⟨n,r,b⟩ := z
  cases b <;> by_cases h : r < n <;>
    simp [Valid,near,de,Nat.sub_pos_iff_lt,h] at ok yc ⊢ <;> omega

theorem accepts : checkTiming k o x y = some z ↔ z.Consistent k o x y := by
  unfold checkTiming
  dsimp only
  constructor
  · intro obs
    split at obs
    · exact (Option.some.inj obs) ▸ ‹_›
    contradiction
  rintro h
  rw [correct h.1 h.2.2.2 h.2.2.1,if_pos h]

theorem possible (ok : z.Valid k) :
    z.Consistent k o x y ↔
      ∃ t : Int, near 1 o t ∧ near 1 x (t+z.dc) ∧ near 1 y (t+z.de) := by
  unfold Consistent near
  constructor
  · intro h
    exact ⟨min o (min (x-z.dc) (y-z.de))+1, by omega⟩
  rintro ⟨t,h⟩
  exact ⟨ok,by omega⟩

theorem observed (ok : z.Valid k) (eo : near 1 o t) (ex : near 1 x (t+z.dc))
    (ey : near 1 y (t+z.de)) : checkTiming k o x y = some z := by
  exact accepts.mpr ((possible ok).mpr ⟨t,eo,ex,ey⟩)

/-- Two ticks per stamp already allow ambiguity with the reference exact. -/
theorem sharp :
    counts [true,false] ≠ counts [true,true] ∧
    (∀ z ∈ [counts [true,false],counts [true,true]],
      near 2 17 z.dc ∧ near 2 31 z.de) := by
  decide +kernel

end Pinwheel.Collective.Feedback.Calendar.Counts
