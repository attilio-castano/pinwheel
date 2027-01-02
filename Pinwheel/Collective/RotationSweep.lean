import Pinwheel.Collective.RotationBlocks

/-! The time of each visible change is fixed by its predecessor's
offset. Every source is still fresh when it is used. -/
namespace Pinwheel.Collective.Rotation

open Concept Classical

variable {V M G : Type} {h j k n s b : Nat}
open Meeting
variable {p : Nat} {x : Subset (Fin n)} {v w : Fin n} {i : Fin s}

namespace Budget

variable (b : Budget n s p)

def state (b : Budget n s p) (j : Nat) (x : Subset (Fin n)) : Subset (Place n s)
  | .inl v => x v ∨ ∃ w, x w ∧ addr 1 w = v ∧ p < j+w.val%p
  | .inr i => 0 < j ∧ ∃ w, x w ∧ w.val%p = 0 ∧ b.index w = i

theorem fresh (on : j+v.val%p = p) : b.state j x (b.sender v) ↔ x v := by
  unfold sender; split
  · rename_i zero; rw [state]; constructor
    · rintro ⟨_,w,live,hd,same⟩; rwa [b.head hd zero same] at live
    have pos := b.span; exact fun on => ⟨by omega,v,on,zero,rfl⟩
  rename_i ne; rw [state]; refine ⟨?_,Or.inl⟩
  rintro (live|⟨w,_,eq,lt⟩)
  · exact live
  subst v; have early := prior ne b.span; omega

theorem still (le : j ≤ 1) (x : Subset (Fin n)) (v : Fin n) :
    b.state j x (.inl v) ↔ x v := by
  rw [state]; refine ⟨?_,Or.inl⟩
  rintro (live|⟨w,_,_,lt⟩)
  · exact live
  have rem := Nat.mod_lt w.val b.span; omega

theorem init : b.state 0 = start (fun _ => False) := by
  funext x u; cases u
  · exact propext (b.still (by decide) _ _)
  simp [state,start]

theorem record (x : Subset (Fin n)) :
    image b.save (b.state 0 x) = b.state 1 x := by
  rw [b.init]; funext u; apply propext; cases u
  · rw [b.still (by decide)]; simp [image,start,save]
  rename_i i; simp only [image,state,start,Nat.zero_lt_succ,false_or,true_and]
  constructor
  · rintro ⟨_,⟨v,hd,rfl,eq⟩,live⟩; exact ⟨v,live,hd,Sum.inr.inj eq.symm⟩
  rintro ⟨v,live,hd,eq⟩; exact ⟨.inl v,⟨v,hd,rfl,congrArg Sum.inr eq.symm⟩,live⟩

theorem done (x : Subset (Fin n)) (v : Fin n) :
    b.state (p+1) x (.inl v) ↔ target (addr 1) x v := by
  simp [state,target,show ∀ w : Fin n, p < p+1+w.val%p from fun w => by omega]

theorem sweep (pos : 0 < j) (x : Subset (Fin n)) :
    image (b.send j) (b.state j x) = b.state (j+1) x := by
  funext u; apply propext; cases u
  · rename_i v; rw [image,state,state]; constructor
    · rintro ((old|⟨w,on,eq,lt⟩)|⟨_,⟨w,now,rfl,e⟩,live⟩)
      · exact Or.inl old
      · exact Or.inr ⟨w,on,eq,by omega⟩
      exact Or.inr ⟨w,(b.fresh now).mp live,Sum.inl.inj e.symm,by omega⟩
    rintro (old|⟨w,live,eq,lt⟩)
    · exact Or.inl (Or.inl old)
    by_cases now : j+w.val%p = p
    · exact Or.inr ⟨b.sender w,⟨w,now,rfl,congrArg Sum.inl eq.symm⟩,(b.fresh now).mpr live⟩
    exact Or.inl (Or.inr ⟨w,live,eq,by omega⟩)
  simp [image,state,send,pos]

end Budget

end Pinwheel.Collective.Rotation
