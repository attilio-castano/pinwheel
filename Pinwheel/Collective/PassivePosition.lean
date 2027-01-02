import Pinwheel.Collective.PassiveRegion

/-! Keep every settled role covered by one volunteer. A violation of
any single literal can be preserved by settling one more role.
The rest of the roster can still vary freely. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}
variable {z y : Panel p q} {a' : Fin q} {b : Bool} {m : Nat}

structure Position (p q : Nat) where
  free : List (Fin p × Fin q)
  unique : free.Nodup
  coin : Fin p → Coins q

def Has (s : Position p q) (z : Panel p q) :=
  ∀ i a, (i,a) ∉ s.free → ∀ b, z i a b ↔ s.coin i a = b

structure Move (s r : Position p q) (m : Nat) : Prop where
  keep : ∀ z, Has r z → Has s z
  cost : s.free.length ≤ r.free.length+m

variable {s r l : Position p q}

def chooseCoin (s : Position p q) (i : Fin p) (a : Fin q) (d : Bool) : Position p q :=
  ⟨s.free.erase (i,a),s.unique.erase _,
    fun j b => if (j,b) = (i,a) ∧ (i,a) ∈ s.free then d else s.coin j b⟩

theorem Move.refl (s : Position p q) (m : Nat) : Move s s m := by
  exact ⟨fun _ h => h,Nat.le_add_right _ _⟩

theorem Move.more (h : Move s r m) (le : m ≤ n) : Move s r n := by
  exact ⟨h.keep,Nat.le_trans h.cost (Nat.add_le_add_left le _)⟩

theorem Move.add (a : Move s r m) (b : Move r l n) : Move s l (m+n) := by
  exact ⟨fun z h => a.keep z (b.keep z h),by have := a.cost; have := b.cost; omega⟩

theorem Position.some (s : Position p q) : ∃ z, Has s z := by
  exact ⟨fun i a b => s.coin i a = b,fun _ _ _ _ => Iff.rfl⟩

theorem chooseCoin.move (s : Position p q) (i : Fin p) (a : Fin q) (b : Bool) :
    Move s (chooseCoin s i a b) 1 := by
  constructor
  · intro z ok j k off d
    have keep := ok j k (fun h => off (List.mem_of_mem_erase h)) d
    have no : ¬ ((j,k) = (i,a) ∧ (i,a) ∈ s.free) := fun ⟨eq,on⟩ => off (eq.symm ▸ on)
    exact keep.trans (by simp only [chooseCoin,if_neg no])
  simp only [chooseCoin,List.length_erase]
  split <;> omega

theorem Has.keep (ok : Has s z) (i : Fin p) (a : Fin q) (b : Bool) :
    ∃ r, Move s r 1 ∧ ∀ y, Has r y → (y i a b ↔ z i a b) := by
  let d := if z i a b then b else !b
  refine ⟨_,chooseCoin.move s i a d,?_⟩
  intro y after
  rw [after i a s.unique.not_mem_erase]
  by_cases on : (i,a) ∈ s.free
  · simp [chooseCoin,on,d]
  simpa [chooseCoin,on] using (ok i a on b).symm

end Pinwheel.Collective.Passive
