import Pinwheel.Collective.PoolingOrder

/-! A decoder only has to answer one Boolean question. Quantifying
over populations nevertheless forces a genuine order embedding. -/
namespace Pinwheel.Collective.Pooling

open Classical

variable {A I : Type}
variable {le : A → A → Prop} {meet : A → A → A} {yes : A → Prop}
variable {a b : A} {p q : A → Prop} {e : A → I → Nat}

variable {t : Nat}

def Levels (e : A → I → Nat) (t : Nat) := ∀ a i, e a i < t

def Floor (e : A → I → Nat) (le : A → A → Prop) (d : A → I → Nat) :=
  ∀ a i k, k ≤ d a i ↔ Read e (above le a) i k

theorem leastOf (p : Nat → Prop) (n : Nat) (ex : p n) :
    ∃ k, p k ∧ ∀ m, p m → k ≤ m := by
  induction n using Nat.strongRecOn
  rename_i n ih
  by_cases top : ∀ m, p m → n ≤ m
  · exact ⟨n,ex,top⟩
  obtain ⟨m,small⟩ := not_forall.mp top
  obtain ⟨on,low⟩ := Classical.not_imp.mp small
  exact ih _ (by omega) on

theorem Reduced.floor (r : Reduced le meet yes) (e : A → I → Nat) : ∃ d, Floor e le d := by
  suffices ∀ a i, ∃ k, ∀ u, u ≤ k ↔ Read e (above le a) i u by
    exact axiomOfChoice (fun a => axiomOfChoice (this a))
  intro a i
  obtain ⟨k,⟨x,up,eq⟩,small⟩ := leastOf (fun k => ∃ x, le a x ∧ e x i = k) (e a i) ⟨a,r.refl a,rfl⟩
  refine ⟨k,fun u => ⟨?_,?_⟩⟩
  · exact fun sub y mem => Nat.le_trans sub (small _ ⟨y,mem,rfl⟩)
  exact fun lower => eq ▸ lower x up

theorem Reduced.force (r : Reduced le meet yes) (ok : Enough e le yes)
    {d : A → I → Nat} (glb : Floor e le d) : Embeds d le := by
  intro a b
  constructor
  · intro sub i
    apply (glb b i _).mpr
    intro x hi
    exact (glb a i _).mp (Nat.le_refl _) x (r.trans sub hi)
  intro code
  have eq : Read e (above le a) = Read e (pool (above le a) (above le b)) := by
    funext i k; apply propext; constructor
    · intro on; rintro x (left|right)
      · exact on x left
      exact (glb b i _).mp (Nat.le_trans ((glb a i _).mpr on) (code i)) x right
    exact fun read x hit => read x (Or.inl hit)
  have same := r.faithful ok eq (r.cone a) (r.union (r.cone a) (r.cone b))
  exact same.symm ▸ r.right a b

theorem cost (r : Reduced le meet yes) (I : Type) (t : Nat) :
    (∃ e : A → I → Nat, Levels e t ∧ Enough e le yes) ↔
      ∃ d : A → I → Nat, Levels d t ∧ Embeds d le := by
  constructor
  · rintro ⟨e,small,ok⟩
    obtain ⟨d,glb⟩ := r.floor e
    exact ⟨d,fun x i => Nat.lt_of_le_of_lt ((glb x i _).mp (Nat.le_refl _) x (r.refl x)) (small x i),
    r.force ok glb⟩
  rintro ⟨d,small,ok⟩
  exact ⟨d,small,r.sufficient ok⟩

end Pinwheel.Collective.Pooling
