import Pinwheel.Collective.SingleBusPins
import Pinwheel.Collective.SevenSplit
import Pinwheel.Collective.PassiveNets

/-! Which two-bank layouts keep all the table contacts? Voting
cares only whether both banks are low. The lookup cares which one
appears on the first input. -/
namespace Pinwheel.Collective.SingleBus

namespace Layout

open Program.StreamingReady

/-- False is wire A. A true turn means that B goes to input zero. -/
def front (side turn : Port → Bool) : Reach :=
  fun i j => decide (side i = turn j)

variable (side turn : Port → Bool)

def Fits : Prop :=
  side 0 = turn 1 ∧ side 1 = turn 2 ∧ side 2 = turn 3 ∧ side 3 = turn 5 ∧
  side 4 = turn 6 ∧ side 5 = turn 6

theorem fits : Keeps (front side turn) ↔ Fits side turn := by
  constructor
  · intro h
    exact ⟨of_decide_eq_true (h 0 (by decide)), of_decide_eq_true (h 1 (by decide)),
           of_decide_eq_true (h 2 (by decide)), of_decide_eq_true (h 3 (by decide)),
           of_decide_eq_true (h 4 (by decide)), of_decide_eq_true (h 5 (by decide))⟩
  rintro ⟨h0,h1,h2,h3,h4,h5⟩ i hi
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide +kernel
  rcases choices with h|h|h|h|h|h <;> subst i <;> apply decide_eq_true
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  exact h5

theorem exists_turn : (∃ order, Keeps (front side order)) ↔ side 4 = side 5 := by
  simp only [fits]
  constructor
  · rintro ⟨_,_,_,_,_,p,q⟩
    exact p.trans q.symm
  intro h
  refine ⟨fun i => match i.val with
      | 1 => side 0
      | 2 => side 1
      | 3 => side 2
      | 5 => side 3
      | _ => side 5, ?_⟩
  exact ⟨rfl,rfl,rfl,rfl,h,rfl⟩

theorem reads (x : Address) (b : Board) (q : Pitch) :
    (∃ order, ∀ f j, Reads f x b q j (observe (front side order) b (intent f x b q) j)) ↔
      side 4 = side 5 := by
  simp only [← essential,exists_turn]

theorem separate (i j : Port) (h : front side turn i j) :
    front side (fun k => !turn k) i j = false := by
  simp [front] at *
  simp [h]

def wiring (h : Fits side turn) : Wiring :=
  ⟨front side turn, front side (fun k => !turn k), (fits side turn).mpr h, separate side turn⟩

def order (i : Port) := decide (5 ≤ i.val)

def shared := wiring Seven.bank order ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

variable (b : Board) (j : Port) (get : Nat → Port → Pins)

def used (i : Port) := (get (b.lag i j) i).enabled[0]

theorem low : Bank.high get (taps b j (front side turn)) = false ↔
    Seven.line side (used b j get) (turn j) := by
  simp [Bank.high, List.all_eq_false, taps, front, Seven.line, used]

def pair : Bank.Pair Port :=
  ⟨taps b j (front side turn), taps b j (front side (fun k => !turn k))⟩

/-- Pad zero belongs to exactly one bank. Neither spare output enters
a bank. A swapped input order changes the labels, even on a layout
that loses a trigger. -/
def drivers (p : Port × Bool) :=
  let w := pair side turn b p.1
  (if p.2 then w.y else w.x).map fun t => (t.chip,t.pin)

theorem conductors : Netlist.Realizes (drivers side turn b)
    (fun p => some (if p.2 then !(turn p.1) else turn p.1))
    (fun d => if d.2 = 0 then some (side d.1) else none) := by
  rintro ⟨r,s⟩ ⟨i,p⟩
  by_cases h : p = 0
  · subst p
    cases s <;> simp [drivers,pair,taps,front]
  cases s <;> simp [drivers,pair,taps,front,h,Ne.symm h]

theorem same (h : Fits side turn) : pair side turn b j = links b j (wiring side turn h) := rfl

/-- No fit hypothesis. This includes the wiring control at the table owner. -/
theorem coincidence :
    Seven.test.matches (Bank.sample (pair side turn b j) get) = true ↔
      Seven.Both side (used b j get) := by
  have test : ∀ x y : Bool,
      Seven.test.matches (BitVec.ofNat 2 (x.toNat+2*y.toNat)) = true ↔
        x = false ∧ y = false := by decide +kernel
  rw [Bank.sample,test]
  simp only [pair,low]
  constructor
  · rintro ⟨a,c⟩ s
    by_cases eq : s = turn j
    · exact eq.symm ▸ a
    have other : s = !turn j := by cases s <;> cases t : turn j <;> simp_all
    exact other.symm ▸ c
  exact fun all => ⟨all _,all _⟩

end Layout

end Pinwheel.Collective.SingleBus
