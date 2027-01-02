import Pinwheel.Collective.PassiveTest

/-! Count the restrictions of a test by packing each plan into
q coins. No enumeration of commands, inputs or decoder tables. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}

def Small (u : Trial p q) := Few (Critical u) ((2^q)^p)

theorem faces (p q : Nat) : Whole (Face p q) ((2^q*q)^p) := by
  exact ((Pairs.flags.arrows q).prod (Pairs.fins q)).arrows p

theorem incidences {s : Face p q → Prop} (a : Fin q) (atRow : ∀ e, s e → ∀ i, Relevant (c i) (d i) (e i)) :
    Few s ((2^q)^p) := by
  obtain ⟨code,inject⟩ := Classical.axiomOfChoice (fun i => packed a (c i) (d i))
  obtain ⟨l,nd,_,full⟩ := faces p q
  let good (e) := decide (s e)
  refine ⟨l.filter good,?_,fun e hit => List.mem_filter.mpr ⟨full _,decide_eq_true hit⟩⟩
  apply Whole.bound ((Pairs.flags.arrows q).arrows p) (f := fun e i => code i (e i))
    (nd.sublist List.filter_sublist)
  intro x hx y hy eq
  have inList (e) (ok : e ∈ l.filter good) := of_decide_eq_true (List.mem_filter.mp ok).2
  funext i
  exact inject i (atRow x (inList x hx) i) (atRow y (inList y hy) i) (congrFun eq i)

theorem sparse (a : Fin q) (atRow : ∀ e, Critical u e → ∀ i, Relevant (c i) (d i) (e i)) :
    Small u := by
  exact incidences a atRow

theorem Allowed.small (three : 3 ≤ p) (pos : 0 < q) (h : Allowed u) : Small u := by
  cases h
  · rename_i c
    exact sparse (c := c) (d := c) ⟨0,pos⟩ (fun _ => constrained)
  · rename_i c d
    exact sparse (c := c) (d := d) ⟨0,pos⟩ (fun _ => Passive.mixed)
  exact ⟨[],Nat.zero_le _,fun _ yes => False.elim (Passive.two three yes)⟩

theorem cover (price : Few (fun _ : Face p q => True) (n*(2^q)^p)) : q^p ≤ n := by
  have rich := Pairs.distinct (p := fun _ => True) (faces p q) id (fun _ => trivial) (fun _ _ h => h)
  have le := Pairs.capacity rich price
  rw [Nat.mul_pow,Nat.mul_comm] at le
  exact Nat.le_of_mul_le_mul_right le (Nat.pow_pos (Nat.pow_pos (by decide)))

end Pinwheel.Collective.Passive
