import Pinwheel.Collective.FiveFilter

/-! A successful batch of bit tests implies the original row checks.
The table may admit extra links but it can never discard a required one. -/
namespace Pinwheel.Collective.Five

open Colors

variable {p : Machine} {g : Test} {w : List Test} {x y : State} {q : View Nat}
variable {i j d : Nat} {t : Fin 9} {s u : Bool}

namespace Book

variable {b : Book} {f : Filter} {i n : Nat}

def follow (b : Book) (p : Machine) (d : Nat) (t : Fin 9) :=
  decide (target d t < b.size) &&
    agree (unpack (b.row (target d t))) (rename (route d t) (change p (unpack d) (column t)))

def check (b : Book) (p : Machine) (f : Filter) (d : Nat) (t : Fin 9) :=
  !(f.possible (unpack d)).testBit t.val || b.follow p d t

def nine (f : Fin 9 → Bool) :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8

def Masked (b : Book) (p : Machine) (f : Filter) (i n : Nat) :=
  ∀ j : Fin n, i+j.val < b.size →
    (!agree (unpack (b.row (i+j.val))) lose &&
      nine (b.check p f (b.row (i+j.val)))) = true

theorem fromNine {a : Fin 9 → Bool} (h : nine a) (t : Fin 9) : a t := by
  have slots : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by
    revert t
    decide +kernel
  simp only [nine,Bool.and_eq_true] at h
  rcases slots with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> grind

theorem required (safe : Filter.Covers p f) (h : b.check p f d t) :
    b.edge p d t := by
  by_cases pass : eligible p (unpack d) (column t)
  · have bit := Filter.present safe pass
    simpa [check,edge,follow,bit,pass] using h
  simp [edge,pass]

theorem unmask (safe : Filter.Covers p f) (h : b.Masked p f i n) :
    b.Portion p i n := by
  intro k ok
  obtain ⟨stop,all⟩ := Bool.and_eq_true _ _ |>.mp (h k ok)
  exact ⟨stop,fun t => required safe (fromNine all t)⟩

end Book

end Pinwheel.Collective.Five
