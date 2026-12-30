import Pinwheel.Collective.CalendarCode
import Pinwheel.Collective.DrainClock

/-! How to read the joint bitmap statistics at the Ready boundary.
All times are in guard ticks relative to the first empty symbol. -/
namespace Pinwheel.Collective.Feedback.Calendar

open Drain (Row time Curve)
open PairClock Program.StreamingReady

structure Counts where
  slots : Nat
  starts : Nat
  finalBit : Bool
  deriving DecidableEq, Repr

def counts (xs : List Bool) : Counts := ⟨xs.count true, runs false xs, last false xs⟩

def latest (k : Nat) := 6*k+21+k%2

namespace Counts

variable (a : Counts) (k : Nat)

def Valid :=
  a.starts ≤ a.slots ∧ a.slots + a.starts ≤ k + a.finalBit.toNat ∧
  a.finalBit.toNat ≤ a.starts ∧ (0 < a.slots → 0 < a.starts)
deriving Decidable

def dc := 5+6*(a.slots+a.starts)-5*a.finalBit.toNat

def de := 21+12*a.starts-5*a.finalBit.toNat+(decide (a.starts < a.slots)).toNat

def read (x y : Nat) : Counts :=
  let z := decide (x % 6 = 0)
  let r := (y+5*z.toNat-21)/12
  ⟨x/6-r,r,z⟩

def decode (k x y : Nat) : Option Counts :=
  let z := read x y
  if z.Valid k ∧ z.dc = x ∧ z.de = y then some z else none

theorem recover : read a.dc a.de = a := by
  obtain ⟨n,r,b⟩ := a
  unfold dc de read
  cases b <;> by_cases x : r < n <;> simp [x] <;> omega

theorem valid (xs : List Bool) : (counts xs).Valid xs.length := by
  have h := bounds false xs
  simpa [Valid,counts] using h

theorem accept (ok : a.Valid k) : decode k a.dc a.de = some a := by
  simp [decode,recover,ok]

theorem check {x y : Nat} (ok : decode k x y = some a) :
    a.Valid k ∧ a.dc = x ∧ a.de = y := by
  unfold decode at ok
  dsimp only at ok
  split at ok
  · rename_i h
    exact (Option.some.inj ok) ▸ h
  contradiction

theorem deadline (ok : a.Valid k) : max a.dc a.de ≤ latest k := by
  obtain ⟨n,r,b⟩ := a
  cases b <;> by_cases x : r < n <;> simp [Valid,latest,dc,de,x] at ok ⊢ <;> omega

theorem predicts (ok : a.Valid k) :
    time (mark a.finalBit) (1+a.slots+a.starts-a.finalBit.toNat) (1+a.starts) = (a.dc,a.de) := by
  obtain ⟨n,r,b⟩ := a
  cases b
  all_goals simp only [time,show Drain.curve (mark false) = ⟨0,1,1,1,10,0,0,0,0,0⟩ from rfl,
    show Drain.curve (mark true) = ⟨1,1,2,2,6,1,1,19,3,2⟩ from rfl]
  all_goals by_cases test : r < n
  all_goals simp [Curve.dc,Curve.de,Curve.offset,Valid,dc,de,test] at ok ⊢
  all_goals first | omega | split <;> omega

end Counts

variable {α : Type} (oneOwner : α) (others : List α) (tests : List (α → Bool))
variable {a t : Nat} {p d : Program} {h : Pair a p d}

def origin (t k : Nat) := t+4+4*(4+9*k)

structure Result (h : Pair a p d) (t k : Nat) (z : Counts) : Prop where
  observed : Drain.Observed h t z.dc z.de
  limit : max z.dc z.de ≤ latest k
  recover : ∀ x y, Drain.Observed h t x y → Counts.decode k x y = some z

theorem calendar (ok : Drain.Correct) (cfg : Drain.Config p d)
    (l : Armed c h.left t 0) (r : Armed e h.right t 0) (go : Wired h t true)
    (line : Symbols h (t+4) (wire oneOwner others tests))
    (cl : (h.left.state (t+2)).remaining.toNat = 3+6*tests.length)
    (er : (h.right.state (t+2)).remaining.toNat = 3+3*tests.length)
    (idle : Drain.Clear h (origin t tests.length) (latest tests.length)) :
    Result h (origin t tests.length) tests.length (counts (joint oneOwner others tests)) := by
  let xs := joint oneOwner others tests
  let z := counts xs
  have len : xs.length = tests.length := joint_length _ _ _
  have valid : z.Valid tests.length := len ▸ Counts.valid xs
  obtain ⟨land,pl,pr,cFee,eFee⟩ := accounting xs
  rw [len] at cFee eFee
  rw [meet] at line
  have cut := Drain.ready l r go line (cl.trans cFee.symm) (er.trans eFee.symm) pl pr
  change Drain.Coupled h (t+4+4*(packet xs).length) ⟨run first (packet xs), left xs, right xs⟩ at cut
  rw [land,length,len] at cut
  have stops := Drain.predicts ok (mark z.finalBit) pl pr
  have eq : time (mark z.finalBit) (left xs) (right xs) = (z.dc,z.de) := z.predicts _ valid
  rw [eq] at stops
  have le := z.deadline _ valid
  have result := Drain.measure cfg cut idle stops le
  refine ⟨result,le,?_⟩
  intro x y found
  obtain ⟨rfl,rfl⟩ := found.unique result
  exact z.accept _ valid

/-- Alternating isolated slots attain the deadline at every length. -/
def stagger : Nat → List Bool
  | 0 => []
  | 1 => [true]
  | k+2 => true :: false :: stagger k

theorem every (k : Nat) :
    (stagger k).length = k ∧ (counts (stagger k)).de = latest k := by
  match k with
  | 0 | 1 => decide +kernel
  | k+2 =>
    obtain ⟨len,hit⟩ := every k
    simp [stagger,len]
    have step : counts (true::false::stagger k) =
        ⟨(counts (stagger k)).slots+1,(counts (stagger k)).starts+1,(counts (stagger k)).finalBit⟩ := by
      simp [counts,runs,last,edge,Nat.add_comm]
    rw [step]
    simp only [Counts.de,latest,Nat.add_lt_add_iff_right] at hit ⊢
    have small : (counts (stagger k)).finalBit.toNat ≤ 1 := by
      cases (counts (stagger k)).finalBit <;> decide
    omega

end Pinwheel.Collective.Feedback.Calendar
