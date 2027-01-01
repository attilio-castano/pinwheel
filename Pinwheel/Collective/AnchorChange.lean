import Pinwheel.Collective.AnchorStay

/-! A new entrant either preserves every earlier decision or first forces a persistent one. -/
namespace Pinwheel.Collective.Anchor

open Inhibit
open Radix (Live value)

variable {ι : Type} {g h : Group ι} {s r : States ι} {a b : ι}
  {u : Command ι} {xs : List (Command ι)} {k n : Nat}

theorem change (e : Same g s r) (ha : a ∈ g) (h : Stays g a s xs) (b : ι) :
    (seen g s xs = seen (b::g) r xs ∧ Stays (b::g) a r xs) ∨
    (seen g s xs < seen (b::g) r xs ∧
      ∃ k, k < xs.length ∧ (seen g s xs).testBit k = false ∧ Marks b xs k) := by
  induction xs generalizing s r
  · exact .inl ⟨rfl,show Live r a from by unfold Live; rw [← e _ ha]; exact h⟩
  rename_i u xs ih
  by_cases eq : yes (b::g) u r = yes g u s
  · have nextEq := e.step ha h.1 eq
    specialize ih nextEq h.2
    rcases ih with ⟨same,live⟩|⟨lt,k,small,zero,mark⟩
    · left
      refine ⟨by rw [num,num,eq,same],?_,live⟩
      unfold Live; rw [← e _ ha]; exact h.1
    · right
      refine ⟨?_,k,by simp; omega,?_,mark.later small u⟩
      · rw [num,num,eq]; omega
      · rw [tailBit g s u small,zero]
  · have new := e.add u b
    have d : yes g u s = false ∧ yes (b::g) u r = true ∧
        listens u r b = true ∧ speaks u b = true := by
      cases l : yes g u s <;> cases q : yes (b::g) u r <;> simp [l,q] at eq new ⊢ <;> exact new
    right
    refine ⟨?_,xs.length,by simp,by rw [head,d.1],Marks.here d.2.2.1 d.2.2.2 xs⟩
    have small := seen_lt g (next g u s) xs
    rw [num,num,d.1,d.2.1]
    simp
    omega

theorem mono (ha : a ∈ g) (h : Stays g a s xs) (b : ι) :
    seen g s xs ≤ seen (b::g) s xs := by
  rcases change (fun _ _ => rfl) ha h b with x|x
  · exact Nat.le_of_eq x.1
  · exact Nat.le_of_lt x.1

end Pinwheel.Collective.Anchor
