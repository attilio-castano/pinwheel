import Pinwheel.Collective.CoverageClock

/-! Invert the timestamp pair. Their difference counts covered runs
followed by a gap. The other measurement contains the number of
incomplete groups and the final bit. Times are integers throughout. -/
namespace Pinwheel.Collective.Feedback.Coverage

open Calendar (Counts counts)
open Calendar.Counts (near)

def completed (x y : Int) := (2*(y-x-5)+4).toNat / 11

def read (k : Nat) (o x y : Int) : Counts :=
  let h := completed x y
  let j := (x-o-17+6*(h : Int)+2).toNat / 6
  ⟨k-j/2,h+j%2,j%2 == 1⟩

def Consistent (k : Nat) (z : Counts) (o x y : Int) :=
  z.Valid k ∧ near 2 (x-o) (dc k z) ∧ near 2 (y-o) (de k z) ∧
    near 2 (y-x) ((de k z : Int)-dc k z)
deriving Decidable

def observe (k : Nat) (o x y : Int) :=
  let z := read k o x y
  if Consistent k z o x y then some z else none

variable {k : Nat} {z : Counts} {o x y t : Int}

theorem referenceFree (ok : z.Valid k)
    (diff : near 2 (y-x) ((de k z : Int)-dc k z)) :
    completed x y = gaps z := by
  obtain ⟨small,_,_,_⟩ := limits ok
  unfold completed
  simp only [near,dc,de] at diff
  omega

theorem correct (ok : z.Valid k)
    (diff : near 2 (y-x) ((de k z : Int)-dc k z)) (xc : near 2 (x-o) (dc k z)) :
    read k o x y = z := by
  rw [read,referenceFree ok diff]
  obtain ⟨n,r,b⟩ := z
  cases b <;> simp [Counts.Valid,near,dc,gaps] at ok xc ⊢
  all_goals omega

theorem accepts : observe k o x y = some z ↔ Consistent k z o x y := by
  unfold observe
  dsimp only
  constructor
  · intro obs
    split at obs
    · exact (Option.some.inj obs) ▸ ‹_›
    contradiction
  rintro h
  rw [correct h.1 h.2.2.2 h.2.1,if_pos h]

theorem possible (ok : z.Valid k) :
    Consistent k z o x y ↔
      ∃ t : Int, near 1 o t ∧ near 1 x (t+dc k z) ∧ near 1 y (t+de k z) := by
  unfold Consistent near
  constructor
  · intro h
    exact ⟨min o (min (x-dc k z) (y-de k z))+1, by omega⟩
  rintro ⟨t,h⟩
  exact ⟨ok,by omega⟩

theorem observed (ok : z.Valid k) (eo : near 1 o t) (ex : near 1 x (t+dc k z))
    (ey : near 1 y (t+de k z)) : observe k o x y = some z := by
  exact accepts.mpr ((possible ok).mpr ⟨t,eo,ex,ey⟩)

/-- Acceptance certifies the existence of a bitmap of the given length.
All bitmaps are realizable using one distinct request per group. A
specific, more constrained request list may rule out some of them. -/
theorem inverse : observe k o x y = some z ↔
    ∃ (bs : List Bool) (t : Int), bs.length = k ∧ counts bs = z ∧
      near 1 o t ∧ near 1 x (t+dc k z) ∧ near 1 y (t+de k z) := by
  rw [accepts]
  constructor
  · intro ok
    obtain ⟨bs,len,answer⟩ := Counts.attainable.mp ok.1
    obtain ⟨t,noise⟩ := (possible ok.1).mp ok
    exact ⟨bs,t,len,answer,noise⟩
  rintro ⟨bs,t,rfl,rfl,h⟩
  exact (possible (Counts.valid bs)).mpr ⟨t,h⟩

theorem hardware {a u c e : Nat} {p d : Program.StreamingReady.Program} {h : PairClock.Pair a p d}
    (ok : Result h u k z) (obs : Drain.Observed h u c e)
    (ref : near 1 o u) (leftStop : near 1 x (u+c : Nat)) (rightStop : near 1 y (u+e : Nat)) :
    observe k o x y = some z := by
  obtain ⟨rfl,rfl⟩ := obs.unique ok.observed
  exact observed ok.valid ref (by simpa using leftStop) (by simpa using rightStop)

/-- 1100 at origin zero and 1010 at origin three can report
the same triple at two ticks per stamp. -/
theorem sharp :
    let a := counts [true,true,false,false]
    let b := counts [true,false,true,false]
    a ≠ b ∧ near 2 1 0 ∧ near 2 34 (dc 4 a) ∧ near 2 46 (de 4 a) ∧
      near 2 1 3 ∧ near 2 34 (3+(dc 4 b : Int)) ∧ near 2 46 (3+(de 4 b : Int)) := by
  decide +kernel

end Pinwheel.Collective.Feedback.Coverage
