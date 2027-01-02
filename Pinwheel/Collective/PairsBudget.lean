import Pinwheel.Collective.PairsStage

/-! A static set of taps for the whole execution. Debit each data tap
to the unique batch carrying that pair. -/
namespace Pinwheel.Collective.Pairs

open Concept Crossing Classical

variable {G : Type} {d h j : Nat}
variable {r : Nat → Context (Node d) G} {w t : Nat}
variable {m n : Nat} {p : Parts d h}

abbrev Tap (d n : Nat) := Node d × Group d n

def ownsTap (a : Fin m → Fin d) (e : Tap d n) :=
  (∃ i b, e = (some (a i,b),.inl (a i,b))) ∨
  (∃ i, ∃ w : Word m, e = (some (a i,w i),.inr (pad n w)))

def alarm (e : Tap d n) := ∃ v, e = (none,.inr v)

theorem groupCount : Few (fun _ : Group d n => True) (d*2+2^n) := by
  have u : Few (fun v : Group d n => ∃ x, Sum.inl x = v) (d*2) :=
    cover ((fins d).prod flags) Sum.inl (fun _ f => f)
  have l : Few (fun v : Group d n => ∃ x, Sum.inr x = v) (2^n) :=
    cover (flags.arrows n) Sum.inr (fun _ f => f)
  apply (u.add l).imp
  rintro (x|x) _
  · exact Or.inl ⟨x,rfl⟩
  exact Or.inr ⟨x,rfl⟩

theorem owned (a : Fin m → Fin d) : Few (ownsTap (n := n) a) (debit m) := by
  apply Few.add
  · apply cover ((fins m).prod flags) (fun v => (some (a v.1,v.2),.inl (a v.1,v.2)))
    rintro _ ⟨i,b,rfl⟩
    exact ⟨(i,b),rfl⟩
  apply cover ((fins m).prod (flags.arrows m)) (fun v => (some (a v.1,v.2 v.1),.inr (pad n v.2)))
  rintro _ ⟨i,b,rfl⟩
  exact ⟨(i,b),rfl⟩

theorem alarmCount : Few (alarm (n := n) (d := d)) (2^n) := by
  apply cover (flags.arrows n) (fun w => (none,.inr w))
  rintro _ ⟨w,rfl⟩
  exact ⟨w,rfl⟩

theorem estimated (p : Parts d h) (n : Nat) :
    Wired (board n p) h (d*2+2^n) (total (fun j => debit (p.size j))+2^n) := by
  refine ⟨groupCount.imp (fun _ _ => trivial),?_⟩
  have endpoints := collect (fun j => ownsTap (n := n) (p.item j)) (fun j => debit (p.size j))
    (fun j => owned (p.item j))
  apply (endpoints.add alarmCount).imp
  rintro ⟨y,b⟩ ⟨j,on⟩
  rw [board.atStep] at on
  cases y <;> cases b <;> simp only [stage] at on
  · exact Or.inr ⟨_,rfl⟩
  · rename_i x y; subst y; obtain ⟨i,e⟩ := x
    obtain ⟨k,z,rfl⟩ := p.all i
    exact Or.inl ⟨k,Or.inl ⟨z,e,rfl⟩⟩
  obtain ⟨w,rfl,i,rfl⟩ := on
  exact Or.inl ⟨j,Or.inr ⟨i,w,rfl⟩⟩

end Pinwheel.Collective.Pairs
