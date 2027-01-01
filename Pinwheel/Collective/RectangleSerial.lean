import Pinwheel.Collective.RectangleCode

/-! Parities of single speakers generate a linear span of their left response functions. -/
namespace Pinwheel.Collective.Rectangle

open Layers (cube member unique)
variable {n m k p : Nat} {x y z : Label} {ls : List (List Box)} {l : List Box}
variable {g : List Label} {r : Box} {i j : Nat}

def serial (l : List Box) : List (List Box) := l.map (fun r => [r])

def XOR (g : List Label) (l : List Box) :=
  ∀ x ∈ g, ∀ y ∈ g, read (serial l) x y = decide (x ≠ y)

def col (l : List Box) (y : Label) := fun x => read (serial l) x y

def combine (l : List Box) : List Label → (Label → Bool)
  | [] => fun _ => false
  | y::ys => Conversation.add (col l y) (combine l ys)

def family (l : List Box) := l.map Box.a

open Conversation (Span)

theorem colStep : col (r::l) y = Conversation.add (fun x => r.a x && r.b y) (col l y) := by
  funext x
  simp [col,serial,read,active,Conversation.add,Box.holds]

theorem generated : Span (family l) (col l y) := by
  induction l
  · exact .zero
  rename_i r l ih
  rw [colStep]
  apply Span.sum
  · cases b : r.b y
    · simp only [Bool.and_false]
      exact .zero
    · simp only [Bool.and_true]
      exact Span.row List.mem_cons_self
  · exact ih.enlarge fun _ h => List.mem_cons_of_mem _ h

theorem columns : Span (family l) (combine l g) := by
  induction g
  · exact .zero
  rename_i y g ih
  exact Span.sum generated ih

theorem countOther : (g.countP fun y => decide (x ≠ y)) + g.count x = g.length := by
  induction g
  · rfl
  rename_i y g ih
  rw [List.countP_cons,List.count_cons,List.length_cons]
  by_cases h : x = y
  · subst y
    simp at ih ⊢
    omega
  · simp [h,Ne.symm h] at ih ⊢
    omega

theorem columnParity (u : ∀ y ∈ g, col l y x = decide (x ≠ y)) :
    combine l g x = Standings.odd (g.countP fun y => decide (x ≠ y)) := by
  induction g
  · rfl
  rename_i y g ih
  rw [combine,Conversation.add,u _ List.mem_cons_self,ih (fun z h => u _ (List.mem_cons_of_mem _ h)),
    List.countP_cons,Standings.oddStep,Bool.xor_comm]

theorem allColumns (p : XOR g l) (a : x ∈ g) (u : g.Nodup) (e : g.length%2 = 0) :
    combine l g x = true := by
  have w := countOther (x:=x) (g:=g)
  rw [u.count,if_pos a] at w
  rw [columnParity (p x a),Standings.odd,decide_eq_true_eq]
  omega

end Pinwheel.Collective.Rectangle
