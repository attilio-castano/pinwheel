import Pinwheel.Collective.RevivalOrder

/-! Each letter can empty a group of singleton inputs and reload a full input simultaneously. -/
namespace Pinwheel.Collective.Revival

open Inhibit

variable {ι : Type} {g xs ys : List ι} {x y i j : ι} {u : Command ι}
  {s : States ι} {w v : List (Command ι)} {f : ι → ι} {enable : Bool}
  [DecidableEq ι] {a b c : Option ι}

def marked (f : ι → ι) (c : Option ι) (x : ι) :=
  decide (f x ≠ x ∧ c = some (f x))

/-- A writes in front of an older recovery. The last two commands have no
new destination and are enabled independently of all external votes. -/
def mask (f : ι → ι) (enable : Bool) (a c : Option ι) : Command ι :=
  ⟨true,enable,fun i => marked f c i || decide (a = some i),
    fun i => decide (a ≠ some i)⟩

def schedule (f : ι → ι) (enable : Bool) (a b : Option ι) : List ι → List (Command ι)
  | [] => [mask f true a none,mask f true b none]
  | y::ys => mask f enable a (some y) :: schedule f enable b (some y) ys

theorem asks (hx : x ∈ g) :
    reply g (mask f enable a c) (hot x) =
      (enable && (marked f c x || decide (a = some x))) := by
  apply Bool.eq_iff_iff.mpr
  simp [reply,hot,mask]
  grind

theorem singleton (hx : x ∈ g) :
    act g (mask f enable a c) (hot x) =
      if enable ∧ f x ≠ x ∧ c = some (f x) ∧ a ≠ some x then empty else hot x := by
  unfold act
  rw [asks hx,membership hx]
  simp only [mask,marked,Bool.true_and,if_true]
  by_cases A : a = some x <;> by_cases C : c = some (f x) <;>
    by_cases M : f x = x <;> cases enable <;> simp_all
  all_goals funext i; by_cases h : i = x <;> simp [hot,empty,h,A]

theorem reload (hy : y ∈ g) (f : ι → ι) (c : Option ι) :
    act g (mask f true (some y) c) full = hot y := by
  have high : g.any full = true := List.any_eq_true.mpr ⟨y,hy,rfl⟩
  have hit : reply g (mask f true (some y) c) full = true := by
    simp only [reply,mask,Bool.true_and]
    exact List.any_eq_true.mpr ⟨y,hy,by simp [full]⟩
  unfold act
  rw [hit,high]
  funext i
  simp [mask,hot,full,eq_comm]

theorem flush (hx : x ∈ g) (f : ι → ι) (a : Option ι) :
    act g (mask f true a none) (hot x) = hot x := by
  simp [singleton hx]

end Pinwheel.Collective.Revival
