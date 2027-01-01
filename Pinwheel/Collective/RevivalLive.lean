import Pinwheel.Collective.InhibitBounds

/-! Forget the renewal phase, but retain the behavior on empty sets. -/
namespace Pinwheel.Collective.Revival

open Inhibit

variable {ι : Type} {g xs ys : List ι} {x y i j : ι} {u : Command ι}
  {s : States ι} {w v : List (Command ι)} {f : ι → ι} {enable : Bool}

abbrev Live (ι : Type) := ι → Bool

def free (s : States ι) : Live ι := fun i => !muted (s i)
def empty : Live ι := fun _ => false
def full : Live ι := fun _ => true

def reply (g : List ι) (u : Command ι) (a : Live ι) :=
  u.data && u.enable && g.any (fun i => a i && u.offer i)

def act (g : List ι) (u : Command ι) (a : Live ι) : Live ι :=
  if u.data && g.any a then
    if reply g u a then fun i => a i && !u.drop i else a
  else full

def run (g : List ι) (a : Live ι) : List (Command ι) → Live ι
  | [] => a
  | u::w => run g (act g u a) w

theorem says (g : List ι) (u : Command ι) (s : States ι) :
    yes g u s = reply g u (free s) := by
  apply Bool.eq_iff_iff.mpr
  simp [yes,reply,free,listens,speaks]
  grind

theorem anyone (g : List ι) (u : Command ι) (s : States ι) :
    present g u s = (u.data && g.any (free s)) := by
  apply Bool.eq_iff_iff.mpr
  simp [present,listens,free]
  grind

theorem one (g : List ι) (u : Command ι) (s : States ι) :
    free (next g u s) = act g u (free s) := by
  funext i
  unfold act
  rw [←anyone,←says]
  unfold free next
  rw [tail_pins]
  cases present g u s <;> cases yes g u s <;> simp [full]

theorem through (g : List ι) (s : States ι) (w : List (Command ι)) :
    free (play g s w).finish = run g (free s) w := by
  induction w generalizing s
  · rfl
  · rename_i u w ih
    simp [play,run,ih,one]

def data (w : List (Command ι)) := ∀ u ∈ w, u.data = true

variable [DecidableEq ι]

def hot (x : ι) : Live ι := fun i => decide (i = x)

def Implements (g : List ι) (f : ι → ι) (w : List (Command ι)) :=
  data w ∧ ∀ x ∈ g, run g (hot x) w = hot (f x)

theorem inject : Function.Injective (@hot ι _) := by
  intro x y h
  have p := congrFun h x
  simpa [hot] using p

theorem membership (hx : x ∈ g) : g.any (hot x) = true := by
  exact List.any_eq_true.mpr ⟨x,hx,decide_eq_true rfl⟩

omit [DecidableEq ι] in
theorem lose (u : Command ι) (g : List ι) : act g u empty = full := by
  simp [act,empty]

theorem two (hx : x ∈ g) (on : u.data = true) :
    act g u (hot x) = hot x ∨ act g u (hot x) = empty := by
  unfold act
  rw [on,membership hx]
  simp only [Bool.true_and,if_true]
  split
  · by_cases e : u.drop x = true
    · right
      funext i
      by_cases h : i = x <;> simp [hot,empty,h,e]
    · left
      funext i
      by_cases h : i = x <;> simp [hot,h,e]
  · exact Or.inl rfl

end Pinwheel.Collective.Revival
