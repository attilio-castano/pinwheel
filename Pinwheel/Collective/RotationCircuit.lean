import Pinwheel.Collective.MeetingRead
import Pinwheel.Collective.RotationSweep

/-! The construction uses one group per visible or hidden position.
Each point can always reach its own group. Other routes have fixed endpoints. -/
namespace Pinwheel.Collective.Rotation

open Concept Classical

variable {V M G : Type} {h j k n s b : Nat}
open Meeting
variable {p : Nat} {x : Subset (Fin n)} {v w : Fin n} {i : Fin s}

namespace Budget

variable (b : Budget n s p)

def headPos (n p : Nat) (i : Fin s) : Place n s :=
  if ok : i.val*p < n then .inl ⟨i.val*p,ok⟩ else .inr i

def input (b : Budget n s p) : Place n s → Place n s
  | .inl v => b.sender (back v)
  | .inr i => headPos n p i

theorem input.save (hd : v.val%p = 0) :
    b.input (.inr (b.index v)) = .inl v := by
  have eq : (b.index v).val*p = v.val := by
    have total := Nat.mod_add_div v.val p; rw [hd,Nat.zero_add,Nat.mul_comm] at total; exact total
  rw [input,headPos,dif_pos (by rw [eq]; exact v.isLt)]
  exact congrArg Sum.inl (Fin.ext eq)

theorem sparse (j : Nat) (v w : Place n s) (on : b.code j v w) :
    v = w ∨ v = b.input w := by
  rcases on with rfl|on
  · exact Or.inl rfl
  right; unfold pulse at on; split at on
  · obtain ⟨_,hd,rfl,rfl⟩ := on; exact (input.save b hd).symm
  obtain ⟨i,_,rfl,rfl⟩ := on
  have eq : back (addr 1 i) = i := addr.inj 1 (Layout.forward _)
  rw [input,eq]

theorem realizes (h : Nat) : Realizes b.code b.state h := by
  rw [chain]; intro j _ x
  rw [code,oneHop (b.separated j),pulse]
  split
  · subst j; exact b.record x
  exact b.sweep (by omega) x

theorem runs : Solves (addr 1) b.state (p+1) := by
  refine ⟨⟨_,b.init⟩,?_,b.done⟩
  exact fun j le => (chain.mp (b.realizes (p+1)) j le).coherent

end Budget

end Pinwheel.Collective.Rotation
