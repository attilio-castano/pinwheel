import Pinwheel.Collective.AxesTight

/-! Classify a column by the first pure axis on which a right input can activate it. -/
namespace Pinwheel.Collective.Axes

open Rectangle (Label Box Board dot sum size mass whole matrix votes hits active Correct)
variable {n d e : Nat} {x z y u v : Label} {l : List Box} {r q : Box}

def zero (n : Nat) : Label := List.replicate n false

structure Split (d e : Nat) (l : List Box) : Prop where
  first : ∀ x z y : Label, x.length = d → z.length = e → y.length = d →
    active l (x++z) (y++zero e) = dot x y
  last : ∀ x z v : Label, x.length = d → z.length = e → v.length = e →
    active l (x++z) (zero d++v) = dot z v

def frontVote (d e : Nat) (r : Box) :=
  (Layers.cube d).any fun y => r.b (y++zero e)

def backVote (d e : Nat) (r : Box) :=
  (Layers.cube e).any fun v => r.b (zero d++v)

def left (d e : Nat) (l : List Box) := l.filter (frontVote d e)
def right (d e : Nat) (l : List Box) :=
  l.filter fun r => !frontVote d e r && backVote d e r

def lift (e : Nat) (z : Label) (r : Box) : Box :=
  ⟨fun x => r.a (x++zero e) || r.a (x++z),fun y => r.b (y++zero e)⟩

def low (d : Nat) (r : Box) : Box :=
  ⟨fun z => r.a (zero d++z),fun v => r.b (zero d++v)⟩

theorem zeros : (zero n).length = n := by
  exact List.length_replicate

theorem forward : frontVote d e r = true ↔
    ∃ y : Label, y.length = d ∧ r.b (y++zero e) = true := by
  simp [frontVote,List.any_eq_true,Layers.member]

theorem backward : backVote d e r = true ↔
    ∃ v : Label, v.length = e ∧ r.b (zero d++v) = true := by
  simp [backVote,List.any_eq_true,Layers.member]

theorem absent (h : Split d e l) (m : r ∈ l) (b : r.a (zero d++z) = true) (p : z.length = e) :
    frontVote d e r = false := by
  apply Bool.eq_false_iff.mpr
  intro t
  obtain ⟨y,a,u⟩ := forward.mp t
  have k : active l (zero d++z) (y++zero e) = true :=
    List.any_eq_true.mpr ⟨r,m,by simp [Box.holds,b,u]⟩
  rw [h.first _ _ _ zeros p a,zero,Rectangle.dotZero] at k
  contradiction

theorem noBack (h : Split d e l) (m : r ∈ l) (b : r.a (x++zero e) = true) (p : x.length = d) :
    backVote d e r = false := by
  apply Bool.eq_false_iff.mpr
  intro t
  obtain ⟨v,a,u⟩ := backward.mp t
  have k : active l (x++zero e) (zero d++v) = true :=
    List.any_eq_true.mpr ⟨r,m,by simp [Box.holds,b,u]⟩
  rw [h.last _ _ _ p zeros a,zero,Rectangle.dotZero] at k
  contradiction

end Pinwheel.Collective.Axes
