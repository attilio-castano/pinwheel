import Pinwheel.Collective.FlowTwoPaths

/-! Evaluate a sequence of protections and wakes by following only the
right to speak, either from the start or after the first wake. -/
namespace Pinwheel.Collective.Flow.Four

open Screen

variable {ι : Type} {g : List ι} {x y a : Mask ι}
  {w v : List (Cmd ι)} {s : State ι} {p : Cmd ι} {b : Bool}

def freeSet (x y : Mask ι) : State ι := (x,fun i => x i && !y i)

def only : List (Cmd ι) → Prop
  | [] => True
  | .protect _ :: w | .wake :: w => only w
  | _ => False

def menus : List (Cmd ι) → List (Mask ι)
  | [] => []
  | .protect a :: w => a :: menus w
  | _ :: w => menus w

def later : List (Cmd ι) → List (Mask ι)
  | [] => []
  | .wake :: w => menus w
  | _ :: w => later w

def sub (y x : Mask ι) := ∀ i, y i = true → x i = true

theorem exposes (q : sub y x) : yes g x (freeSet x y).2 a = seen g y a := by
  apply Bool.eq_iff_iff.mpr
  simp [yes_iff,seen_iff,freeSet]
  unfold sub at q
  grind

theorem picks (q : sub y x) :
    next g (freeSet x y) (.protect a) = freeSet x (choose g y a) := by
  rw [next,show (freeSet x y).1 = x by rfl,exposes q]
  cases e : seen g y a
  · simp [choose,e,freeSet]
  apply Prod.ext
  · rfl
  funext i
  simp [choose,e,freeSet]
  grind

theorem stays (c : Covers g) (q : sub y x) (u : active y ∨ x = everybody) :
    next g (freeSet x y) .wake = freeSet x y := by
  rw [next,show (freeSet x y).1 = x by rfl,exposes q]
  rcases u with ⟨i,h⟩|rfl
  · rw [if_pos (seen_iff.mpr ⟨i,c i,h,rfl⟩)]; rfl
  rw [ite_self]; rfl

theorem survivors (c : Covers g) (h : only w) (q : sub y x) (u : active y ∨ x = everybody) :
    w.foldl (next g) (freeSet x y) = freeSet x (top g (menus w) y) := by
  induction w generalizing y
  · rfl
  rename_i p w ih
  cases p <;> simp only [only] at h <;> try contradiction
  · rename_i a
    rw [List.foldl_cons,picks q,menus,cons]
    exact ih h (fun i e => q _ (subset e)) (u.imp_left inhabited)
  rw [List.foldl_cons,stays c q u,menus]
  exact ih h q u
  simp

theorem down_path (c : Covers g) (h : only w) (m : active x) :
    (w.foldl (next g) (x,nobody)).2 = down g (menus w) x := by
  have e : (x,nobody) = freeSet x x := by simp [freeSet]; rfl
  rw [e,survivors c h (fun _ u => u) (.inl m)]
  rfl

theorem up_path (c : Covers g) (h : only w) :
    (w.foldl (next g) (x,x)).2 = up g (later w) x := by
  have z (a : Mask ι) : yes g x x a = false := by simp [←Bool.not_eq_true,yes_iff]; grind
  induction w
  · exact double.symm
  rename_i p w ih
  cases p <;> simp only [only] at h <;> try contradiction
  · simp only [List.foldl_cons,next,z,Bool.false_eq_true,if_false,later,ih h]
  have u : next g (x,x) .wake = freeSet everybody (opposite x) := by
    simp [next,z,freeSet,opposite,everybody]
  rw [List.foldl_cons,u,later,survivors (x:=everybody) c h (fun _ _ => rfl) (.inr rfl)]
  simp [freeSet,up,everybody]; rfl

theorem branch (c : Covers g) (h : only w) (z : s.2 = nobody ∨ s.2 = s.1) :
    path g (menus w) (later w) s.1 (w.foldl (next g) s).2 := by
  rcases s with ⟨x,y⟩
  change y = nobody ∨ y = x at z
  rcases z with rfl|rfl
  · by_cases m : active x
    · exact Or.inl ⟨m,down_path c h m⟩
    have e : nobody = x := by
      funext i
      exact (Bool.eq_false_iff.mpr fun q => m ⟨i,q⟩).symm
    exact Or.inr (by rw [e]; exact up_path c h)
  exact Or.inr (up_path c h)

end Pinwheel.Collective.Flow.Four
