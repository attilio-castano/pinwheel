import Pinwheel.Collective.FlowBinary

/-! Six transitions between the ordinary register and the register
carrying a flag. The bit is stored in what the nonmembers may do. -/
namespace Pinwheel.Collective.Flow.Binary

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {x y m : Mask ι} {b : Bool}
  {s u r : Pool ι} {w v : List (Bool × Mask ι)}

def cut (x m : Mask ι) : Mask ι := fun i => x i && m i

def plus (x m : Mask ι) : Mask ι := fun i => x i || m i

theorem enter (c : Covers g) : Does g (enroll x) [A m] (pack (cut x m) false) := by
  apply issue_A
  funext i
  rw [A,update c]
  cases x' : x i <;> cases t : m i <;> simp [enroll,showAt,nobody,x',t,pack,cut]

theorem start (c : Covers g) : Does g (enroll x) [A everybody] (pack x false) := by
  have h : cut x everybody = x := by funext j; simp [cut,everybody]
  simpa only [h] using enter (x:=x) (m:=everybody) c

theorem release (c : Covers g) (h : b = false ∨ seen g (opposite x) m = false) :
    Does g (pack x b) [A m] (enroll x) := by
  have r : (b && seen g (opposite x) m) = false := by grind
  apply issue_A
  funext i
  rw [A,update c,ask (m:=m),r]
  by_cases t : x i = true
  · simp [pack,t,enroll,showAt,nobody]
  have k : b = true → m i = false := by
    intro v
    apply Bool.eq_false_iff.mpr
    intro u
    have z : seen g (opposite x) m = true := seen_iff.mpr ⟨i,c i,by simp [opposite,t],u⟩
    simp [v,z] at r
  cases y : b <;> simp [pack,t,y,enroll,showAt,k] at *

theorem close (c : Covers g) : Does g (pack x b) [A nobody] (enroll x) := by
  exact release c (.inr (by simp [←Bool.not_eq_true,seen_iff,nobody]))

theorem grow (c : Covers g) (h : seen g (opposite x) m = true) :
    Does g (pack x true) [A m] (pack (plus x m) false) := by
  apply issue_A
  funext i
  rw [A,update c,ask (m:=m),h]
  cases x' : x i <;> cases t : m i <;> simp [pack,x',t,plus]

theorem open_all (c : Covers g) : Does g (pack x false) [B m] (pack x true) := by
  apply issue_B (.inr (by rw [ask]; rfl))
  funext i
  rw [B,update c,ask]
  cases t : x i <;> simp [pack,t]

theorem union_B (c : Covers g) (h : seen g (opposite x) (opposite m) = true ∨ m = nobody) :
    Does g (pack x true) [B m] (pack (plus x m) false) := by
  apply issue_B
  · rcases h with e|rfl
    · exact .inl (by simp [ask,e])
    exact .inr (by simp [ask,←Bool.not_eq_true,seen_iff,nobody])
  funext i
  rw [B,update c]
  cases z : x i <;> cases t : m i <;> simp [pack,z,t,plus]

theorem invert (c : Covers g) : Does g (pack x b) [B nobody] (pack x (!b)) := by
  cases b
  · exact open_all c
  have h : plus x nobody = x := by funext i; simp [plus,nobody]
  simpa only [h,Bool.not_true] using union_B (x:=x) c (.inr rfl)

theorem select (c : Covers g) (h : seen g x (opposite m) = true) :
    Does g (enroll x) [B m] (pack (cut x m) false) := by
  apply issue_B (.inl (ballot.trans h))
  funext i
  rw [B,update c,ballot,h]
  cases x' : x i <;> cases t : m i <;> simp [enroll,showAt,nobody,x',t,pack,cut]

theorem load (c : Covers g) : Does g (forget initial) [A x,A nobody] (enroll x) := by
  have h : cut everybody x = x := by funext i; simp [cut,everybody]
  have k := enter (x:=everybody) (m:=x) c
  rw [h] at k
  exact k.thenDo (close c)

end Pinwheel.Collective.Flow.Binary
