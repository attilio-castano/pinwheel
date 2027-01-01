import Pinwheel.Collective.FlowScreen

/-! Encode the right to ask the next question in the answer to this one.
An arbitrary intersection of OR conditions needs no extra sites. -/
namespace Pinwheel.Collective.Flow.Screen

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {x l a b p d u v : Mask ι}
  {t : Test ι} {w : List (Test ι)} {as : List (Mask ι)} {z : Bool}

def seen (g : List ι) (x a : Mask ι) := yes g x nobody a
def signal (z : Bool) (d : Mask ι) := if z then d else nobody
def test (a d : Mask ι) (silent : Mask ι := nobody) : Test ι :=
  { fromSet := a, target := d, silent }

def pair (a d : Mask ι) := [test a everybody,test everybody d]

def chain (d : Mask ι) : List (Mask ι) → List (Test ι)
  | [] => []
  | a::as => pair a (as.headD d) ++ chain d as

theorem seen_iff : seen g x a = true ↔ ∃ i ∈ g, x i = true ∧ a i = true := by
  simp [seen,yes_iff,nobody]

theorem send_test : act g x nobody (test a d u) = signal (seen g x a) d := by
  funext i
  simp only [act,test,edit,signal,seen]
  by_cases h : yes g x nobody a = true <;> simp [h,nobody] at * <;> grind

theorem already : yes g x a a = false := by
  simp [←Bool.not_eq_true,yes_iff]

theorem held : act g x a (test a d u) = nobody := by
  simp [act,test,edit,already]

theorem forward : act g x (signal (!z) a) (test a d u) = signal (z && seen g x a) d := by
  cases z
  · exact held
  exact send_test

theorem invert (ne : seen g x everybody = true) :
    act g x (signal z everybody) (test everybody d u) = signal (!z) d := by
  cases z
  · rw [show signal false (everybody : Mask ι) = nobody by rfl,send_test,ne,Bool.not_false]
  exact held

theorem lengths : (chain d as).length = 2*as.length := by
  induction as
  · rfl
  rename_i j as ih
  simp only [chain,List.length_append,ih,pair,List.length_cons,List.length_nil]
  omega

theorem fold (ne : seen g x everybody = true) :
    walk g x (signal (!z) (as.headD d)) (chain d as) = signal (!(z && as.all (seen g x))) d := by
  induction as generalizing z
  · simp [walk,chain]
  rename_i j as ih
  rw [chain,walk_append,pair,walk_cons,walk_cons,List.headD_cons,forward,invert ne]
  rw [List.all_cons,←Bool.and_assoc]
  exact ih

def Routes (g : List ι) (as : List (Mask ι)) (w : List (Test ι)) (d : Mask ι) :=
  ∀ (x : Mask ι) (z : Bool), seen g x everybody = true →
    walk g x (signal (!z) (as.headD d)) w = signal (!(z && as.all (seen g x))) d

theorem ordinary : Routes g as (chain d as) d := by
  exact fun _ _ ne => fold ne

theorem Routes.thenDo {bs : List (Mask ι)} {v : List (Test ι)}
    (h : Routes g as w (bs.headD d)) (k : Routes g bs v d) : Routes g (as++bs) (w++v) d := by
  intro y e ne
  have hd : (as++bs).headD d = as.headD (bs.headD d) := by cases as <;> rfl
  rw [hd,walk_append,h _ _ ne,k _ _ ne,List.all_append,Bool.and_assoc]

theorem Routes.finish (h : Routes g as w d) (c : Covers g) :
    Flow.finish g (showAt x nobody) (w.map Test.slot) = showAt x (signal (!as.all (seen g x)) d) := by
  rw [applied]
  by_cases e : seen g x everybody = true
  · simpa [signal] using congrArg (showAt x) (h x true e)
  funext i
  have z : x i = false := Bool.eq_false_iff.mpr fun q => e (seen_iff.mpr ⟨i,c i,q,rfl⟩)
  simp [showAt,z]

theorem Routes.move (h : Routes g as w d) (c : Covers g) :
    Moves g (showAt x nobody) (w.map Test.slot) (showAt x (signal (!as.all (seen g x)) d)) := by
  exact ordered_move legal (h.finish c)

end Pinwheel.Collective.Flow.Screen
