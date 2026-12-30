import Pinwheel.Collective.AlternateOptions

/-! Read the first solution either at the state net during the
sweep or from the post-edge BUSY of any one echo. -/
namespace Pinwheel.Collective.Alternate

open Classical Pooling Strobe
open Feedback.Drain (Fell)

variable {n k m j bus t : Nat}
variable {p : Sheet n k m → Prop} {first : Fin n → Fin k → Fin m}
variable {seed : Fin k → Prop} {b : Fin k} {i : Fin n} {a : Fin m}
variable {outer : Tap k m → Chip bus} {inner : Fin k → Chip bus} {r : Nat}

def read (inner : Fin k → Chip bus) (t : Nat) := ¬∃ b, flags inner t b

theorem echo.paid (start : ∃ b, seed b) (best : Options.First (Options.mergeAll p) r) (b : Fin k) :
    spent (pulse first p seed) (n+1) (b,none)+r = n := by
  have same : (fun j => pulse first p seed j (b,none)) = latched first p seed :=
    funext (fun _ => propext echo)
  rw [spent,same]
  exact (loop start).balance best

theorem route (start : ∃ b, seed b) :
    Path (outward first p) (inward first p) (pulse first p seed) (state first p seed) n := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
  rintro ⟨b,_|a⟩
  · obtain ⟨r,best⟩ := Options.firstOf (Options.mergeAll p)
    have paid := echo.paid (first := first) start best b
    omega
  rw [spent.add,Pooling.bit,if_neg skip,Nat.add_zero]
  exact spent.bound _ _ _

theorem select (start : ∃ b, seed b) (best : Options.First (Options.mergeAll p) r)
    (machine : Machine outer inner (outward first p) (inward first p) t n seed)
    (clock : Tail outer inner t n) :
    (∀ j, j ≤ n → ∀ d, d < 2 → (read inner (t+8*j+d) ↔ r < j)) ∧
    (∀ b, Fell (outer (b,none)).run (t+8*n+13+4*r)) := by
  have run := route (first := first) (p := p) start
  have live := Machine.go machine run clock
  constructor
  · intro j le d lt
    rw [read,(live.read j le).eq lt]
    exact (loop start).prefix best le
  intro b
  have edge := live.out (b,none)
  have eq := echo.paid (first := first) start best b
  rwa [show n-spent (pulse first p seed) (n+1) (b,none) = r by omega] at edge

theorem answer {x y : Formula.Table n k m}
    (start : ∃ b, seed b)
    (machine : Machine outer inner (outward first (Options.pair x y))
      (inward first (Options.pair x y)) t n seed)
    (clock : Tail outer inner t n) :
    (read inner (t+8*n+1) ↔ Formula.available n k m x y) ∧
    (∀ b, Fell (outer (b,none)).run (t+8*n+13+4*Options.date x y)) := by
  obtain ⟨see,done⟩ := select start (Options.pair.date x y) machine clock
  exact ⟨(see n (Nat.le_refl _) 1 (by decide)).trans (Options.date.exists x y),done⟩

end Pinwheel.Collective.Alternate
