import Pinwheel.Collective.CancelScan

/-! Every survivor policy attainable by full renewal has a reciprocal implementation using at most all pairs minus n−2 slots. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}
  {es : List (ι × ι)} {rho : ι → ι → Nat}

def sufficesFor (w v : List (Action ι)) (xs : List ι) :=
  ∀ x y z, Triple xs x y z → first w x y z → first v x y z

def worst (n : Nat) := Admit.edges n+2-n

theorem first.excludes (f : first v x y z) : ¬first v y z x ∧ ¬first v z x y := by
  unfold first at *
  rw [comm v y x,comm v z x]
  omega

theorem sufficesFor.same (h : Small w xs) (e : sufficesFor w v xs) : Cancel.same w v xs := by
  intro x y z d
  refine ⟨e x y z d,?_⟩
  intro best
  rcases choice h d with q|q|q
  · exact q
  · exact absurd (e _ _ _ d.rotate q) best.excludes.1
  exact absurd (e _ _ _ d.rotate.rotate q) best.excludes.2

theorem sufficesFor.small (h : Small w xs) (e : sufficesFor w v xs)
    (m : duels v) (all : fullSet v xs) : Small v xs := by
  apply m.fair.small all
  intro x y z d
  rcases choice h d with q|q|q
  · exact .inl (e _ _ _ d q)
  · exact .inr (.inl (e _ _ _ d.rotate q))
  exact .inr (.inr (e _ _ _ d.rotate.rotate q))

theorem compress (h : Small w xs) (nod : xs.Nodup) (d : 2 ≤ xs.length) :
    ∃ v, duels v ∧ v.length = worst xs.length ∧ Small v xs ∧
      ∀ ys ⊆ xs, ys.Nodup → run w ys = run v ys := by
  classical
  obtain ⟨es,o,len,ok,all⟩ := order nod (time w)
  have a := checked nod (show symmetric (time w) from comm w) ok o
  have e : sufficesFor w (endAt (scan xs es)) xs :=
    fun _ _ _ tri sooner => a.respects all tri sooner
  have g := e.small h a.dual (a.done all)
  refine ⟨_,a.dual,?_,g,(interface h g).mp (e.same h)⟩
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil xs (show xs ≠ [] by intro eq; simp [eq] at d)
  have := a.cost_eq all m
  unfold worst
  omega

end Pinwheel.Collective.Cancel
