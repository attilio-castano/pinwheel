import Pinwheel.Collective.ConceptLoop

/-! Exactly when a list can be shortened to one closure. Bound the
number of columns by factoring through an intermediate representation. -/
namespace Pinwheel.Collective.Concept

variable {X G : Type} {f g : Subset X → Subset X}

theorem fuse (a : Closure f) (b : Closure g) :
    Closure (fun s => g (f s)) ↔ ∀ s, below (f (g s)) (g (f s)) := by
  constructor
  · intro joined s
    have sub := a.mono (b.mono (a.grows s))
    have step := sub.trans (b.grows _)
    change below _ (g (f (g (f s)))) at step
    have eq : g (f (g (f s))) = g (f s) := joined.stable _
    rwa [eq] at step
  intro le
  refine ⟨fun s => (a.grows s).trans (b.grows _),fun {_ _} st => b.mono (a.mono st),?_⟩
  intro s
  have fit := b.mono (le (f s))
  rw [a.stable,b.stable] at fit
  exact fit.symmEq ((a.grows _).trans (b.grows _))

theorem compress (a : Closure f) (encoder : Subset X → G) (decoder : G → Subset X)
    (factor : ∀ s, decoder (encoder s) = f s) :
    close (fun x k => ¬ f (decoder k) x) = f := by
  funext s
  apply below.symmEq
  · intro x reached
    apply Classical.byContradiction
    intro no
    have out : ¬f (decoder (encoder s)) x := by rwa [factor,a.stable]
    obtain ⟨y,ys,missing⟩ := reached (encoder s) out
    change ¬f (decoder (encoder s)) y at missing
    rw [factor,a.stable] at missing
    exact missing (a.grows _ _ ys)
  intro x yes b edge
  apply Classical.byContradiction
  intro fail
  have sub : below s (f (decoder b)) := fun y ys => Classical.byContradiction fun no => fail ⟨y,ys,no⟩
  have on := a.mono sub x yes
  rw [a.stable] at on
  exact edge on

theorem run.after (r : Nat → Context X G) (s : Subset X) (j k : Nat) :
    run r s (j+k) = run (fun i => r (j+i)) (run r s j) k := by
  induction k
  · rfl
  rename_i k ih
  rw [Nat.add_succ,run,ih,run]

theorem once (r : Nat → Context X G) (h : Nat) :
    Closure (fun s => run r s h) ↔ ∀ s, Common r h (run r s h) := by
  constructor
  · exact fun op s => (common _ _ _).mp (op.stable s)
  intro ok
  exact ⟨fun s => run.keep _ _ _,fun {_ _} => run.mono _ _,fun s => (common _ _ _).mpr (ok s)⟩

theorem foldAt (r : Nat → Context X G) {h j : Nat} (le : j < h)
    (ok : ∀ s, Common r h (run r s h)) :
    ∃ u : Context X (Subset G), close u = fun s => run r s h := by
  have factor (s : Subset X) :
      run (fun i => r (j+1+i)) (residual (r j) (hit (r j) (run r s j))) (h-(j+1)) = run r s h := by
    have eq := run.after r s (j+1) (h-(j+1))
    rw [Nat.add_sub_of_le le] at eq
    exact eq.symm
  exact ⟨_,compress ((once r h).mpr ok) (fun s => hit (r j) (run r s j))
    (fun m => run (fun i => r (j+1+i)) (residual (r j) m) (h-(j+1))) factor⟩

end Pinwheel.Collective.Concept
