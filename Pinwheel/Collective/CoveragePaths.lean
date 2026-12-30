import Pinwheel.Collective.CoverageCode

/-! Schedules for independent questions at arbitrary positions.
A fixed slot sends its bit. A question sends zero if supplied and
one if missing. The phase must remember the previous Boolean and
the existence of a miss. We study two possible additional obligations
on equal answers, equal phase and equal C price modulo two.
To get the upper bounds we only need the all-supplied path, one
miss anywhere and, for parity only, two misses separated by
two or three question indices. The remaining field records how
many questions are still inside this window. -/
namespace Pinwheel.Collective.Feedback.Density

open Index Weight

inductive Mode
  | loose
  | priced
  | fixed
  deriving DecidableEq, Repr, Inhabited

inductive Cell
  | zero
  | one
  | ask
  deriving DecidableEq, Repr

structure Mark where
  side : Bool
  missed : Bool
  q : Nat
  odd : Bool
  remaining : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

def starts (i j : Nat) : List Mark := [⟨false,false,i,false,0⟩,⟨true,false,j,false,0⟩]

def cost (p : Mode) := if p = .loose then 2 else 1
def credit (p : Mode) := match p with
  | .loose => 2
  | .priced => 7
  | .fixed => 0

def initial (p : Mode) := match p with
  | .loose => 5
  | .priced => 0
  | .fixed => 3

def bonus (p : Mode) (k : Nat) := min 2 (cost p * k)

def Cell.query (a : Cell) := decide (a = .ask)
def Cell.level (a : Cell) (b : Bool) := match a with
  | .zero => false
  | .one => true
  | .ask => b

def Mark.allow (m : Mark) (p : Mode) :=
  !m.missed || (p == .priced && decide (0 < m.remaining ∧ m.remaining < 3))

def Mark.after (m : Mark) (p : Mode) (a : Cell) (b : Bool) :=
  if !a.query then m.remaining
  else if !b then m.remaining-1
  else if p == .priced && !m.missed then 3 else 0

def Mark.take (m : Mark) (p : Mode) (a : Cell) (b : Bool) : Mark :=
  let x := a.level b
  ⟨m.side,m.missed || (a.query && b),hop m.q x,
    m.odd ^^ (p == .priced && (table false x).testBit m.q),m.after p a b⟩

def fan (p : Mode) (a : Cell) (m : Mark) : List Mark :=
  if a.query && m.allow p then [m.take p a false,m.take p a true] else [m.take p a false]

def layer (p : Mode) (xs : List Mark) (a : Cell) := xs.flatMap (fan p a)
def walk (p : Mode) (xs : List Mark) (w : List Cell) := w.foldl (layer p) xs

def tag (m : Mark) := (m.side,m.missed)

def agrees (p : Mode) (m n : Mark) :=
  (m.q = n.q → tag m = tag n) ∧
    (tag m = tag n → (p = .fixed → m.q = n.q) ∧ (p = .priced → m.odd = n.odd))
deriving Decidable

def Good (p : Mode) (xs : List Mark) (w : List Cell) :=
  ∀ m ∈ walk p xs w, ∀ n ∈ walk p xs w, agrees p m n

def Claims (p : Mode) (i j : Nat) (w : List Cell) :=
  Good p (starts i j) w

variable {p : Mode} {xs ys : List Mark} {a : Cell} {w : List Cell} {m n : Mark}

def Allowed (p : Mode) (xs : List Mark) :=
  ∀ m ∈ xs, ∀ n ∈ xs, m.q = n.q →
    tag m = tag n ∧ (p = .priced → m.odd = n.odd)
deriving Decidable

structure Shift where
  swap : Bool
  left : Bool
  right : Bool
  deriving DecidableEq, Repr, Inhabited

def rename (d : Shift) (m : Mark) : Mark :=
  ⟨m.side ^^ d.swap,m.missed,m.q,m.odd ^^ (if m.side then d.right else d.left),m.remaining⟩

theorem take_low (h : m ∈ xs) (p : Mode) (a : Cell) :
    m.take p a false ∈ layer p xs a := by
  apply List.mem_flatMap.mpr
  exact ⟨m,h,by simp [fan]; split <;> simp⟩

theorem Good.allowed (h : Good p xs w) : Allowed p xs := by
  induction w generalizing xs
  · intro m hm n hn eq
    have ok := h m hm n hn
    exact ⟨ok.1 eq,(ok.2 (ok.1 eq)).2⟩
  rename_i a w ih
  have next : Allowed p (layer p xs a) := ih h
  intro m hm n hn eq
  have pair := next _ (take_low hm _ _) _ (take_low hn _ _) (by simp [Mark.take,eq])
  simp [tag,Mark.take,eq] at pair ⊢
  exact pair

theorem walk_sub (p : Mode) (w : List Cell) (sub : ys ⊆ xs) :
    walk p ys w ⊆ walk p xs w := by
  induction w generalizing xs ys
  · exact sub
  rename_i a w ih
  apply ih (xs := layer p xs a) (ys := layer p ys a)
  intro i mem
  obtain ⟨m,hm,u⟩ := List.mem_flatMap.mp mem
  exact List.mem_flatMap.mpr ⟨m,sub hm,u⟩

theorem Good.sub (h : Good p xs w) (smaller : ys ⊆ xs) : Good p ys w := by
  have s := walk_sub p w smaller
  exact fun m hm n hn => h m (s hm) n (s hn)

theorem commute (d : Shift) (p : Mode) (a : Cell) (m : Mark) (b : Bool) :
    (rename d m).take p a b = rename d (m.take p a b) := by
  simp [rename,Mark.take,Mark.after]
  exact bne_comm

theorem relabel (d : Shift) (p : Mode) (a : Cell) (xs : List Mark) :
    layer p (xs.map (rename d)) a = (layer p xs a).map (rename d) := by
  simp [layer,List.flatMap_map,List.map_flatMap]
  congr 1
  funext x
  unfold fan
  simp only [show (rename d x).allow p = x.allow p from rfl]
  split <;> simp [commute]

theorem walk_labels (d : Shift) (p : Mode) (xs : List Mark) (w : List Cell) :
    walk p (xs.map (rename d)) w = (walk p xs w).map (rename d) := by
  induction w generalizing xs
  · rfl
  rename_i a w ih
  simp only [walk,List.foldl_cons,relabel]
  exact ih _

theorem Good.rename (h : Good p xs w) (d : Shift) :
    Good p (xs.map (Density.rename d)) w := by
  unfold Good
  rw [walk_labels]
  intro m hm n hn
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hn
  have ok := h x hx y hy
  simp [agrees,tag,Density.rename] at ok ⊢
  grind

theorem Claims.swap {i j : Nat} (h : Claims p j i w) :
    Claims p i j w := by
  apply (Good.rename h ⟨true,false,false⟩).sub
  intro m hm
  simp [starts,rename] at hm ⊢
  exact hm.symm

theorem Claims.distinct {i j : Nat} (h : Claims p i j w) : i ≠ j := by
  intro eq
  have u := Good.allowed h _ (by exact List.mem_cons_self) _
    (List.mem_cons_of_mem _ List.mem_cons_self) eq
  simp [tag] at u

end Pinwheel.Collective.Feedback.Density
