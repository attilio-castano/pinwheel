import Pinwheel.Collective.FlowGuard
import Pinwheel.Collective.FlowOverrides

/-! A second implementation of the very same reference-bit instruction
set, now using only availability and no extra sites. If X is empty the
two representations of the flag coincide. -/
namespace Pinwheel.Collective.Flow.Screen

open Duplex

variable {ι : Type} {g : List ι} {i : ι}

open Polarity Colors

def flag (x : Mask ι) (b : Bool) := if b then enroll x else blocked x
def pulse (a : Mask ι) := (test a everybody).slot

variable {n : Nat} {x s : Mask ι} {z : SetOf n} {b : Bool}
  {k : Selection n} {w : List (Selection n)}

def opposite (x : Mask ι) : Mask ι := fun i => !x i

def opcode : Selection n → List (Action (Fin n))
  | none => [pulse everybody]
  | some m => [pulse everybody,pulse m]

def translate (w : List (Selection n)) := w.flatMap opcode

theorem double : opposite (opposite x) = x := by
  funext j
  simp [opposite]

theorem forward_flag : finish g (flag x b) [pulse s] = flag x (!(b && seen g x s)) := by
  cases b
  · change step g (test s everybody).slot (showAt x everybody) = enroll x
    rw [acted]
    simp [act,test,edit,show yes g x everybody s = false by simp [←Bool.not_eq_true,yes_iff,everybody],enroll]
  change step g (test s everybody).slot (showAt x nobody) = _
  rw [acted,send_test]
  cases seen g x s <;> rfl

theorem empty_flag (c : Covers g) (e : seen g x everybody ≠ true) : flag x b = enroll x := by
  funext i
  have p : x i = false := Bool.eq_false_iff.mpr fun a => e (seen_iff.mpr ⟨i,c i,a,rfl⟩)
  cases b <;> simp [flag,enroll,blocked,showAt,p]

theorem toggle (c : Covers g) : finish g (flag x b) [pulse everybody] = flag x (!b) := by
  rw [forward_flag]
  by_cases h : seen g x everybody = true
  · simp [h]
  rw [empty_flag c h,empty_flag c h]

theorem cut {m : SetOf n} : seen (List.finRange n) (opposite z) m = outside z m := by
  apply Bool.eq_iff_iff.mpr
  simp [seen_iff,opposite,catches,More]

theorem instruction : Moves (List.finRange n) (flag (opposite z) b) (opcode k)
    (flag (opposite z) (stepRef z b k)) := by
  have c : Covers (List.finRange n) := List.mem_finRange
  apply ordered_move
  · cases k <;> simp only [opcode,Valid,List.mem_cons,List.not_mem_nil,or_false] <;>
    grind [Legal,pulse,test,Test.slot]
  cases k
  · exact toggle c
  rename_i m
  rw [opcode,show [pulse everybody,pulse m] = [pulse everybody] ++ [pulse m] by rfl,
    finish_append,toggle c,forward_flag,cut,stepRef]
  simp

theorem transfer : Moves (List.finRange n) (flag (opposite z) b) (translate w)
    (flag (opposite z) (execute z b w)) := by
  exact Moves.fold (step:=stepRef z) (compile:=opcode) (fun _ _ _ => instruction)

theorem program {f : SetOf n → Bool} : Moves (List.finRange n) (enroll z)
    (translate (table (f ∘ opposite))) (flag z (f z)) := by
  have a := transfer (z:=opposite z) (b:=true) (w:=table (f ∘ opposite))
  rw [Polarity.universal,Function.comp_apply,double] at a
  exact a

theorem translations : (translate w).length = w.length + (w.filter Option.isSome).length := by
  induction w
  · rfl
  rename_i k v ih
  simp only [translate,List.flatMap_cons,List.length_append] at ih ⊢
  cases k <;> simp [opcode,ih] <;> omega

theorem one_test {f : SetOf n → Bool} {ds : List (SetOf n)} :
    ((code f b ds).filter Option.isSome).length = ds.length := by
  induction ds generalizing b
  · simp [code,orient]
  rename_i k ds ih
  rw [code,List.filter_append,List.length_append]
  simp [ih,orient]

theorem duration {f : SetOf n → Bool} : (translate (table f)).length ≤ 3*2^n+1 := by
  rw [translations,table,one_test,Colors.size]
  have a := Polarity.short (f:=f) (b:=true) (l:=rows n)
  rw [Colors.size] at a
  omega

end Pinwheel.Collective.Flow.Screen
