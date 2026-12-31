import Pinwheel.Collective.HallExtremes

/-! Increasing one capacity preserves the ordering and charges
exactly the cuts containing that requester. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}
variable {mark tag : List Bool} {upper : Bool} {v : Nat}
variable {cs : List Bid}

inductive Raise : List Bid → Nat → List Bid → Prop
  | here (b : Bid) (bs : List Bid) :
      Raise (b::bs) 0 ({b with cap := b.cap+1}::bs)
  | later {bs cs : List Bid} {i : Nat} (b : Bid) :
      Raise bs i cs → Raise (b::bs) (i+1) (b::cs)

def Paid (mark : List Bool) (i w v : Nat) :=
  (On mark i ∧ v = w+1) ∨ (¬On mark i ∧ v = w)

theorem Raise.fits (r : Raise bs i cs) :
    (∀ b ∈ bs, Gamma n p b.wants) ↔ (∀ b ∈ cs, Gamma n p b.wants) := by
  induction r
  · simp
  rename_i ih
  simp only [List.forall_mem_cons,ih]

theorem Raise.order (r : Raise bs i cs) : Ordered n bs ↔ Ordered n cs := by
  induction r
  · simp [Ordered]
  rename_i b r ih
  simp only [Ordered,ih,r.fits]

theorem Raise.amount (r : Raise bs i cs) : capacity cs = capacity bs + 1 := by
  induction r
  · simp [capacity,Nat.add_right_comm]
  rename_i ih
  simp only [capacity,List.map_cons,List.sum_cons] at ih ⊢
  omega

theorem Raise.forward (r : Raise bs i cs) (s : Mark bs mark p w) :
    ∃ v, Mark cs mark p v ∧ Paid mark i w v := by
  induction r generalizing mark p w
  · cases s
    · exact ⟨_,.skip (by assumption),Or.inr ⟨by simp [On],rfl⟩⟩
    refine ⟨_,.add (by assumption),Or.inl ⟨rfl,?_⟩⟩
    simp [Nat.add_right_comm]
  rename_i bs cs i b r ih
  cases s
  · rename_i t
    obtain ⟨_,u,h⟩ := ih t
    exact ⟨_,u.skip,h⟩
  rename_i t
  obtain ⟨_,u,h⟩ := ih t
  refine ⟨_,u.add,?_⟩
  simp only [Paid,On] at h ⊢
  grind

theorem Raise.backward (r : Raise bs i cs) (s : Mark cs mark p v) :
    ∃ w, Mark bs mark p w ∧ Paid mark i w v := by
  induction r generalizing mark p v
  · cases s
    · exact ⟨_,.skip (by assumption),Or.inr ⟨by simp [On],rfl⟩⟩
    refine ⟨_,.add (by assumption),Or.inl ⟨rfl,?_⟩⟩
    simp [Nat.add_right_comm]
  rename_i bs cs i b r ih
  cases s
  · rename_i t
    obtain ⟨_,u,h⟩ := ih t
    exact ⟨_,u.skip,h⟩
  rename_i t
  obtain ⟨_,u,h⟩ := ih t
  refine ⟨_,u.add,?_⟩
  simp only [Paid,On] at h ⊢
  grind

end Pinwheel.Collective.Hall
