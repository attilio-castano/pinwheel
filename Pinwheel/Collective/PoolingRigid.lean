import Pinwheel.Collective.PoolingFull

/-! Every optimal binary order embedding, up to a permutation
of coordinates. A demand is tested by a path within the input.
An approval has only one test table that carries it. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}
variable {u v : Key n k m} {l : I} {two : 2 ≤ k}
variable {f : Fin n → Fin k → Fin k} {j : Fin n} {c : Fin k}

def RawAt (d : Plan n k m → I → Nat) (g : Key n k m → I) :=
  ∀ x u, d x (g u) = raw x u

def unaltered (_ : Fin n) (b : Fin k) := b

variable {g : Key n k m → I}
def Paid (e : Plan n k m → I → Nat) (two : 2 ≤ k) (g : Key n k m → I) :=
  ∀ u, Uses e u (trial two unaltered u) (g u)

theorem Tight.demands (w : Tight e) (three : 3 ≤ k) (all : Function.Surjective g)
    (pay : Paid e two g) (yes : x.ask i b) : e x (g (i,b,none)) = 1 := by
  obtain ⟨p,rfl,h⟩ := holds.row.mp yes
  obtain ⟨l,off,on⟩ := w.find (x := atom p m) (u := (i,p i,none)) ((atom.ask _).mpr rfl)
  obtain ⟨v,rfl⟩ := all l
  have eq := w.single three ⟨p,on⟩ off (pay v).1
  rw [eq]
  have := (w.emb _ _).mp (atom.test.mpr h) (g v)
  have := w.cap x (g v)
  omega

theorem Tight.grants (w : Tight e) (all : Function.Surjective g)
    (pay : Paid e two g) (yes : x.grant i b a) : e x (g (i,b,some a)) = 1 := by
  obtain ⟨l,off,on⟩ := w.find (x := x) (u := (i,b,some a)) yes
  obtain ⟨⟨j,c,_|o⟩,rfl⟩ := all l
  · exact False.elim (atom.off _ (w.need off (pay (j,c,none)).2))
  have eq : (j,c,o) = (i,b,a) := (w.need off (pay (j,c,some o)).2).2.2
  cases eq
  exact on

theorem Tight.rigid (w : Tight e) (three : 3 ≤ k) :
    ∃ g : Key n k m → I, Function.Injective g ∧ Function.Surjective g ∧ RawAt e g := by
  have h : Mirrors (unaltered (n := n) (k := k)) := fun _ _ => rfl
  obtain ⟨g,inj,all,pay⟩ := w.assign (by omega) h
  refine ⟨g,inj,all,?_⟩
  intro x u
  unfold raw bit
  split
  · rename_i hit
    rcases u with ⟨i,b,_|a⟩
    · exact w.demands three all pay hit
    exact w.grants all pay hit
  rename_i off
  have no : e x (g u) ≠ 1 := fun on => off (w.need (pay u).1 on)
  have := w.cap x (g u)
  omega

end Pinwheel.Collective.Pooling
