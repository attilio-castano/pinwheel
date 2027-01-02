import Pinwheel.Collective.RetryChoice
import Pinwheel.Collective.FeedbackSearch

/-! Pack phase and cost into one integer. Each frame takes a unit
step, plus one or two extra positions for a late miss. -/
namespace Pinwheel.Collective.Retry.Index

open Feedback (Digit digits Below)
open Feedback.Index (extract find)

def hop (x : Nat) (b : Bool) := x + 1 + (if b then 0 else x%6 - 3)

def path (q : Nat) : Nat → Nat → Nat
  | 0, _ => q
  | n+1, z => hop (path q n (z/2)) (z%2 == 1)

variable {q m n z x y : Nat} {w : List Bool}

theorem step (small : q ≤ 5) (h : x+6*m = q+6*n) (b : Bool) :
    move 5 q b ≤ 5 ∧ hop x b + 6*(m+fee 5 q b) = move 5 q b+6*(n+1) := by
  have eq : x%6 = q := by omega
  cases b <;> simp [hop,eq,move,fee] <;> grind

theorem follow (q : Digit) (n z : Nat) :
    let w := digits n z
    run 5 q.val w ≤ 5 ∧ path q.val n z + 6*cost 5 q.val w = run 5 q.val w + 6*n := by
  induction n generalizing z
  · exact ⟨by change q.val ≤ 5; omega,rfl⟩
  rename_i n ih
  obtain ⟨s,h⟩ := ih (z/2)
  simp only [Feedback.Index.split,join,sum,path]
  exact step s h _

theorem realizes (q i : Digit) (ok : path q.val n z % 6 = i.val) :
    run 5 q.val (digits n z) = i.val := by
  obtain ⟨s,h⟩ := follow q n z
  omega

theorem paid (q i : Digit) (ok : path q.val n z = i.val+6*m) :
    run 5 q.val (digits n z) = i.val ∧ cost 5 q.val (digits n z)+m = n := by
  obtain ⟨s,h⟩ := follow q n z
  omega

theorem below (n : Nat) (mask : y &&& x = x) : Below (digits n x) (digits n y) := by
  exact ⟨by simp, by rw [Feedback.Index.shared,mask]⟩

/-- Optionally require a fixed miss count. -/
def Target (n z : Nat) (miss : Option Nat) (q i : Digit) :=
  if miss.isSome then path q.val n z = i.val+6*miss.getD 0
  else path q.val n z % 6 = i.val
deriving Decidable

def Verified (table width : Nat) (miss : Option Nat) : Prop :=
  ∀ a b c d e : Digit,
    let z := extract table width a.val b.val c.val d.val e.val
    Target width z miss 0 a ∧ Target width z miss 1 b ∧ Target width z miss 2 c ∧
    Target width z miss 3 d ∧ Target width z miss 4 e
deriving Decidable

def Complete (n : Nat) := ∀ f : Map 5, ∃ u : List Bool, u.length = n ∧
  ∀ q : Digit, run 5 q.val u = (f q).val

def Balanced (n h : Nat) := ∀ f : Map 5, ∃ u : List Bool, u.length = n ∧
  ∀ q : Digit, run 5 q.val u = (f q).val ∧ cost 5 q.val u = h

variable {table : Nat} {miss : Option Nat}

theorem Verified.lookup (v : Verified table n miss) (f : Map 5) (q : Digit) :
    Target n (find table n f) miss q (f q) := by
  obtain ⟨a,b,c,d,e⟩ := v (f 0) (f 1) (f 2) (f 3) (f 4)
  have parts : ∀ i : Digit, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases parts q with rfl | rfl | rfl | rfl | rfl
  all_goals assumption

theorem complete (v : Verified table n none) : Complete n := by
  intro f
  exact ⟨digits n (find table n f),by simp,fun q => realizes q (f q) (v.lookup f q)⟩

theorem balanced (v : Verified table n (some m)) : Balanced n (n-m) := by
  intro f
  refine ⟨digits n (find table n f),by simp,fun q => ?_⟩
  obtain ⟨pos,c⟩ := paid (n := n) (z := find table n f) (m := m) q (f q) (v.lookup f q)
  exact ⟨pos,by omega⟩

/-- Check one proposed pair directly, irrespective of the search procedure. -/
def Selects (n h : Nat) (f g : Map 5) := ∃ u v : List Bool, Below u v ∧
  u.length = n ∧ ∀ q : Digit, run 5 q.val u = (f q).val ∧ run 5 q.val v = (g q).val ∧
    cost 5 q.val u = h ∧ cost 5 q.val v = h

def Certificate (x y n m : Nat) (f g : Map 5) :=
  y &&& x = x ∧ ∀ q : Digit,
    path q.val n x = (f q).val + 6*m ∧ path q.val n y = (g q).val + 6*m
deriving Decidable

def reverse (q : Digit) : Digit := 4-q
def middle (q : Digit) : Digit := Transform.exchange 2 3 q

theorem accept {f g : Map 5} (cert : Certificate x y n m f g) : Selects n (n-m) f g := by
  refine ⟨digits n x,digits n y,below n cert.1,by simp,fun q => ?_⟩
  obtain ⟨a,b⟩ := cert.2 q
  obtain ⟨c,d⟩ := paid q (f q) a
  obtain ⟨e,l⟩ := paid q (g q) b
  exact ⟨c,e,by omega,by omega⟩

theorem examplePair : Selects 55 44 reverse middle := by
  exact accept (x := 0x6186c018336198) (y := 0x6186db19b36198) (m := 11) (n := 55) (by decide +kernel)

end Pinwheel.Collective.Retry.Index
