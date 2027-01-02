import Pinwheel.Collective.FlowReclaim
import Pinwheel.Collective.FlowSettle
import Pinwheel.Collective.FlowBinaryStep

/-! Restore the helper as a special case of a masked write.
The first two slots are already available in the small dictionary. -/
namespace Pinwheel.Collective.Flow.Silence

open Duplex
open Screen (Mask everybody nobody enroll seen)

variable {ι : Type} {g : List ι} {x y : Mask ι}
  {u v : Action (Option ι)} {w : List (Action (Option ι))}
  {k p : Mask ι}

def patch (k p : Mask ι) :=
  [Binary.emit (Binary.A k),Binary.emit (Binary.B nobody)] ++ Fallback.accept everybody p

def replace (x k p : Mask ι) : Mask ι := fun i => (x i && k i) || p i
def addSite (x : Mask ι) (b : Bool) : Mask (Option ι) := fun i => i.elim b x
def reset (ι : Type) := patch (ι:=Option ι) everybody Option.isNone

theorem write (c : Covers g) :
    Moves g (enroll x) (patch k p) (enroll (replace x k p)) := by
  have h := (Binary.enter (x:=x) (m:=k) c).thenDo (Binary.open_all (m:=nobody) c)
  apply Moves.trans h
  apply ordered_move valid_commit
  have z : Binary.pack (Binary.cut x k) true = Screen.showAt everybody (Binary.cut x k) := by
    funext i; simp [Binary.pack,Screen.showAt,everybody]
  rw [z,←Fallback.accept,Fallback.closing]
  congr 1
  funext i
  by_cases a : Binary.cut x k i = true
  · simp [everybody,a,replace,show (x i && k i) = true from a]
  have e : Screen.yes g everybody (Binary.cut x k) everybody = true :=
    Screen.yes_iff.mpr ⟨i,c i,rfl,by simp [a],rfl⟩
  simp [e,everybody,replace,show (x i && k i) = false from Bool.eq_false_iff.mpr a,a]

theorem complete (c : Covers g) : Covers (group g) := by
  intro i
  cases i <;> simp [group,c _]

theorem asMask {b : Bool} : enroll (addSite x b) = state x (bitState b) := by
  funext i
  cases i <;> rfl

theorem restart (c : Covers g) : Returns g (reset ι) x := by
  have h := write (x:=addSite x false) (k:=everybody) (p:=Option.isNone) (complete c)
  have e : replace (addSite x false) everybody Option.isNone = addSite x true := by
    funext i; cases i <;> simp [replace,addSite,everybody]
  rw [e,asMask,asMask] at h
  exact h

theorem reset_length : (reset ι).length = 3 := rfl

def test (s t : Mask ι) : Action ι :=
  ⟨fun i => if s i then .left else .silent,fun i => ⟨t i,false⟩,⟨false,true⟩⟩

def small (x : Mask ι) :=
  [test (addSite (Screen.opposite x) false) everybody,
   test Option.isNone (addSite (Screen.opposite x) false)]

theorem test_pass {s t : Mask ι} : Legal (test s t) := by
  right
  intro i
  simp [test]; grind

theorem hit {s t : Mask ι} {s₀ : Pool ι} :
    step g (test s t) s₀ = fun i =>
      match s₀ i with
      | .ready => if any g s₀ s && t i then .early else .ready
      | .early => if any g s₀ s then .early else .ready
      | .late => .late := by
  have z : answers g (test s t) s₀ = ⟨any g s₀ s,false⟩ := by
    have r (i : ι) : (send (test s t) s₀ i == .right) = false := by simp [send,test]; grind
    have l (i : ι) : (send (test s t) s₀ i == .left) = (free (s₀ i) && s i) := by
      cases z : free (s₀ i) <;> cases y : s i <;> simp [send,test,z,y]
    simp [answers,r,l,any]
  funext i
  rw [step,z]
  cases s₀ i <;> simp [advance,test]

theorem same :
    step (group g) (test (addSite (Screen.opposite x) false) everybody) (state x .early) =
      state everybody .ready := by
  have k : any (group g) (state x .early) (addSite (Screen.opposite x) false) = false := by
    simp [←Bool.not_eq_true,any_iff,state,addSite,group,enroll,Screen.showAt,nobody,Screen.opposite]
  rw [hit,k]
  funext i
  cases i
  · rfl
  rename_i j
  cases e : x j <;> simp [state,enroll,Screen.showAt,nobody,e,everybody]

theorem close :
    step (group g) (test Option.isNone (addSite (Screen.opposite x) false))
      (state everybody .ready) = state x .ready := by
  have k : any (group g) (state everybody .ready) Option.isNone = true :=
    any_iff.mpr ⟨none,by simp [group],rfl,rfl⟩
  rw [hit,k]
  funext i
  cases i
  · rfl
  rename_i j
  cases e : x j <;> simp [state,enroll,Screen.showAt,nobody,e,everybody,Screen.opposite,addSite]

theorem walk (c : Covers g) (z : partialMask x) :
    step (group g) (test (addSite (Screen.opposite x) false) everybody) (state everybody .early) =
      state nobody .early := by
  obtain ⟨i,p⟩ := z
  have k : any (group g) (state everybody .early) (addSite (Screen.opposite x) false) = true :=
    any_iff.mpr ⟨some i,complete c _,rfl,by simp [addSite,Screen.opposite,p]⟩
  rw [hit,k]
  funext j
  cases j <;> rfl

theorem wake {s t : Mask (Option ι)} :
    step (group g) (test s t) (state nobody .early) = state everybody .ready := by
  have k : any (group g) (state nobody .early) s = false := by
    simp [←Bool.not_eq_true,any_iff,state,enroll,Screen.showAt,nobody,group]
  rw [hit,k]
  funext j
  cases j <;> rfl

theorem two (c : Covers g) (z : partialMask x) (a : y = x ∨ y = everybody) :
    Returns g (small x) y := by
  apply ordered_move (valid_cons.mpr ⟨test_pass,valid_cons.mpr ⟨test_pass,by simp [Valid]⟩⟩)
  rcases a with rfl|rfl
  · rw [finish_cons,same,finish_cons,close]; rfl
  rw [finish_cons,walk c z,finish_cons,wake]
  rfl

theorem one :
    Returns g [test nobody nobody] everybody := by
  apply ordered_move (valid_cons.mpr ⟨test_pass,by simp [Valid]⟩)
  rw [finish_cons,hit]
  funext j
  cases j <;> simp [finish,state,enroll,Screen.showAt,everybody,nobody,any,run]

end Pinwheel.Collective.Flow.Silence
