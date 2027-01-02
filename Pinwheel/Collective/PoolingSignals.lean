import Pinwheel.Collective.PoolingSheet

/-! Reading out the whole intersection from two live inputs.
The encoder itself only promised a yes or no for each population. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}

abbrev Signal (I : Type) := I → Nat → Prop

noncomputable def view (g : Key n k m → I) (s : Signal I) :=
  pack (fun i b => s (g (i,b,none)) 1) (fun i b a => s (g (i,b,some a)) 1)

def livePair (e : Plan n k m → I → Nat) (s : Signal I) :=
  ∃ x y, Active x.ask ∧ Active y.ask ∧ Read e (fun z => z = x ∨ z = y) = s

def reachable (e : Plan n k m → I → Nat) (s : Signal I) :=
  ∃ p, (∃ z, p z) ∧ Read e p = s

variable {g : Key n k m → I} {s : Sheet n k m} {u v : Fin k}

theorem readTwo (x y : Plan n k m) (l : I) :
    Read e (fun z => z = x ∨ z = y) l 1 ↔ 1 ≤ e x l ∧ 1 ≤ e y l := by
  refine ⟨fun on => ⟨on x (Or.inl rfl),on y (Or.inr rfl)⟩,?_⟩
  rintro both z (rfl|rfl) <;> exact (by first | exact both.1 | exact both.2)

theorem Recover.pair (ok : Recover e g) (a : Active x.ask) (b : Active y.ask) :
    view g (Read e (fun z => z = x ∨ z = y)) = merge x y := by
  funext j c
  unfold view merge pack
  simp only [readTwo,ok.demand a,ok.demand b]
  split
  · rename_i live
    apply congrArg some
    funext o
    exact propext (and_congr (ok.approval live.1) (ok.approval live.2))
  rfl

theorem Recover.all (ok : Recover e g) (diff : u ≠ v) :
    Many (livePair e) ((2^m+1)^(n*k)) := by
  let f (s : Sheet n k m) := Read e (fun z => z = pad s u ∨ z = pad s v)
  have dec (s) : view g (f s) = s :=
    (ok.pair (pad.live s u) (pad.live s v)).trans (pad.merge diff s)
  apply Pairs.distinct (sheets n k m) f
  · exact fun s => ⟨_,_,pad.live s u,pad.live s v,rfl⟩
  intro a b eq
  exact (dec a).symm.trans ((congrArg (view g) eq).trans (dec b))

theorem observations (three : 3 ≤ k) (size : Few (fun _ : I => True) (n*k*(m+1)))
    (cap : Levels e 2) (ok : Enough e incl accepts) : Many (livePair e) ((2^m+1)^(n*k)) := by
  obtain ⟨_,_,_,h⟩ := recover three size cap ok
  exact h.all (u := ⟨0,by omega⟩) (v := ⟨1,by omega⟩) (by simp)

end Pinwheel.Collective.Pooling
