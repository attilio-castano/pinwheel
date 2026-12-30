import Pinwheel.Collective.Transform

/-! A library of adjacent exchanges and one direction of merge
suffices. Keep the length bound when extending the assignment. -/
namespace Pinwheel.Collective.Transform

variable {k n : Nat} {P : Nat → (Fin k → Fin k) → Prop}

def Neighbors (P : Nat → (Fin k → Fin k) → Prop) :=
  ∀ x y, x.val+1 = y.val → P 1 (exchange x y) ∧ P 1 (collapse x y)

variable (h : Closed P) (g : Neighbors P)
include h g

theorem Closed.line (x y : Fin k) (lt : x.val < y.val) (gap : y.val ≤ x.val+n) :
    P (2*n) (exchange x y) ∧ P (2*n) (collapse x y) ∧ P (2*n) (collapse y x) := by
  induction n generalizing y
  · omega
  rename_i n ih
  by_cases near : x.val+1 = y.val
  · obtain ⟨s,c⟩ := g _ _ near
    have eq : collapse y x = exchange x y ∘ collapse x y := by
      funext i
      simp [exchange,collapse]
      grind
    rw [eq]
    exact ⟨h.pad s (by omega),h.pad c (by omega),h.pad (h.join c s) (by omega)⟩
  let z : Fin k := ⟨y.val-1, by omega⟩
  have edge : z.val+1 = y.val := by dsimp [z]; omega
  have r := (g z y edge).1
  obtain ⟨s,c,d⟩ := ih z (by omega) (by omega)
  have stay : exchange z y x = x := by simp [exchange]; grind
  have take : exchange z y y = z := by simp [exchange]
  rw [show 2*(n+1) = 1+2*n+1 by omega]
  exact ⟨h.exchangeAt r r (inverse z y) stay take s,
    h.collapseAt r r (inverse z y) stay take c, h.collapseAt r r (inverse z y) take stay d⟩

theorem Closed.anyPair (x y : Fin k) :
    P (2*(k-1)) (exchange x y) ∧ P (2*(k-1)) (collapse x y) := by
  by_cases a : x.val < y.val
  · obtain ⟨s,c,_⟩ := h.line g x y a (by omega : y.val ≤ x.val+(k-1))
    exact ⟨s,c⟩
  by_cases b : y.val < x.val
  · obtain ⟨s,_,d⟩ := h.line g y x b (by omega : x.val ≤ y.val+(k-1))
    rw [exchange_comm]
    exact ⟨s,d⟩
  have eq : x = y := Fin.ext (by omega)
  have e : exchange x y = id := by grind [exchange]
  have f : collapse x y = id := by grind [collapse]
  rw [e,f]
  exact ⟨h.pad h.nil (by omega),h.pad h.nil (by omega)⟩

theorem Closed.route (f : Fin k → Fin k) : P (2*(k-1)*k) f := by
  obtain ⟨fn,pf,agree,_⟩ := h.assign (fun x y => (h.anyPair g x y).1)
    (fun x y => (h.anyPair g x y).2) f (List.finRange k)
  have eq : fn = f := funext fun i => agree i (by simp)
  simpa [eq] using pf

end Pinwheel.Collective.Transform
