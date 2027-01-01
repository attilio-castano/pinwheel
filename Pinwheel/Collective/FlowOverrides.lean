import Pinwheel.Collective.FlowReference

/-! Compile a priority list of subset tests. Track the interpretation of
the physical bit so an entire run of writes of one polarity costs one
instruction per row. All tables can be expressed in this way. -/
namespace Pinwheel.Collective.Flow.Polarity

open Duplex Colors

variable {n : Nat} {k z : SetOf n} {a b : Bool}
  {f : SetOf n → Bool} {l : List (SetOf n)} {w v : List (Selection n)}

def patch (f : SetOf n → Bool) (z : SetOf n) (l : List (SetOf n)) (a : Bool) :=
  l.foldl (fun v k => if outside z k then v else f k) a

def orient (n : Nat) (b c : Bool) : List (Selection n) := if b == c then [] else [none]

def code (f : SetOf n → Bool) (b : Bool) : List (SetOf n) → List (Selection n)
  | [] => orient n b true
  | k::l => orient n b (f k) ++ some k :: code f (f k) l

def table (f : SetOf n → Bool) := code f true (rows n)

theorem append : execute z a (w ++ v) = execute z (execute z a w) v := by
  simp [execute]

theorem changed {c : Bool} : execute z (a == b) (orient n b c) = (a == c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem marked {c : Bool} :
    stepRef z (a == c) (some k) = ((if outside z k then a else c) == c) := by
  rw [stepRef]
  cases outside z k <;> cases a <;> cases c <;> rfl

theorem compiled :
    execute z (a == b) (code f b l) = patch f z l a := by
  induction l generalizing a b
  · rw [code,changed]; simp [patch]
  rename_i k l ih
  rw [code,append,changed]
  change execute z (stepRef z (a == f k) (some k)) (code f (f k) l) = _
  rw [marked,ih]
  rfl

theorem ignored (e : ∀ k ∈ l, More z k) : patch f z l a = a := by
  induction l
  · rfl
  rename_i k l ih
  unfold patch
  rw [List.foldl_cons, if_pos (catches.mpr (e k List.mem_cons_self))]
  exact ih (fun _ m => e _ (List.mem_cons_of_mem _ m))

theorem selected (h : l.Pairwise More) (m : z ∈ l) : patch f z l a = f z := by
  induction l generalizing a
  · contradiction
  rename_i k l ih
  obtain ⟨p,h⟩ := List.pairwise_cons.mp h
  change patch _ _ l (if outside z k then a else f k) = _
  rcases List.mem_cons.mp m with e|e
  · subst k; rw [atRow,if_neg (by decide),ignored p]
  exact ih h e

theorem universal : execute z a (table f) = f z := by
  have h := compiled (z:=z) (a:=a) (b:=true) (f:=f) (l:=rows n)
  rw [selected (order n) (enumerate z)] at h
  simpa [table] using h

theorem orient_size (n : Nat) (b c : Bool) : (orient n b c).length ≤ 1 := by
  unfold orient
  split <;> simp

theorem short : (code f b l).length ≤ 2*l.length+1 := by
  induction l generalizing b
  · exact orient_size _ _ _
  rename_i k l ih
  have h := ih (b:=f k)
  have y := orient_size n b (f k)
  rw [code,List.length_append,List.length_cons,List.length_cons]
  omega

theorem width : (group (bank n)).length = n+2 := by
  simp [group,bank]

theorem price : (program (table f)).length ≤ 3*(2*2^n+1) := by
  rw [length,table,←Colors.size n]
  exact Nat.mul_le_mul_left _ short

theorem realizes :
    Moves (group (bank n)) (packed z a) (program (table f)) (packed z (f z)) := by
  have h := chain (z:=z) (a:=a) (w:=table f)
  rwa [universal] at h

end Pinwheel.Collective.Flow.Polarity
