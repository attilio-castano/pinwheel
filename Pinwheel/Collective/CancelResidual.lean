import Pinwheel.Collective.CancelClause

/-! A complete search state for partial survivor requests consists of the pairs already met. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

variable {f : Request ι} {r d : Seen ι}

def allowed (xs : List ι) (f : Request ι) (r : Seen ι) (u : Action ι) :=
  ∀ x y z, Triple xs x y z → virgin r x y z → localOK f u x y z

def done (xs : List ι) (r : Seen ι) :=
  ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → r i j

structure Need (xs : List ι) (f : Request ι) (r : Seen ι) (w : List (Action ι)) : Prop where
  pair : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ¬r i j → time w i j < w.length
  triple : ∀ x y z, Triple xs x y z → virgin r x y z → due f w x y z

def legal (xs : List ι) (f : Request ι) : Seen ι → List (Action ι) → Prop
  | r,[] => done xs r
  | r,u::w => allowed xs f r u ∧ legal xs f (grow r u) w

theorem Need.nil : Need xs f r [] ↔ done xs r := by
  constructor
  · intro h i a j b ne
    exact Classical.byContradiction (fun c => Nat.not_lt_zero _ (h.pair i a j b ne c))
  intro h
  exact ⟨fun i a j b ne c => absurd (h i a j b ne) c,
    fun x y z d e => absurd (h x d.1 y d.2.1 d.2.2.2.1) e.1⟩

theorem Need.step : Need xs f r (u::w) ↔ allowed xs f r u ∧ Need xs f (grow r u) w := by
  constructor
  · intro h
    refine ⟨fun x y z d e => ((clause _ _ _ _ _ _).mp (h.triple x y z d e)).1,?_,?_⟩
    · intro i a j b ne m
      have c := h.pair i a j b ne (fun e => m (.inl e))
      have q : ¬conflict u i j = true := fun e => m (.inr e)
      rw [time,if_neg q,List.length_cons,Nat.add_lt_add_iff_right] at c
      exact c
    intro x y z d e
    obtain ⟨p,q⟩ := virgin_grow.mp e
    exact ((clause _ _ _ _ _ _).mp (h.triple x y z d p)).2 q
  rintro ⟨a,h⟩
  constructor
  · intro i b j c ne m
    rw [time,List.length_cons]
    split
    · exact Nat.zero_lt_succ _
    rename_i no
    exact Nat.succ_lt_succ (h.pair i b j c ne (fun e => e.elim m no))
  intro x y z d e
  exact (clause _ _ _ _ _ _).mpr ⟨a x y z d e,
    fun q => h.triple x y z d (virgin_grow.mpr ⟨e,q⟩)⟩

theorem residual : legal xs f r w ↔ Need xs f r w := by
  induction w generalizing r
  · exact Need.nil.symm
  rename_i u w ih
  rw [legal,ih,Need.step]

end Pinwheel.Collective.Cancel
