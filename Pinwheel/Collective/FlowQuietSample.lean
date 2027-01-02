import Pinwheel.Collective.FlowQuietMatch
import Pinwheel.Collective.BankPins

/-! Use the same input sampler as the connected replay.
Its enabled-bit rule is justified on the solution by the pin proof,
which also certifies low levels and the unused third pad. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open CellRun
open Return

variable (d : Setup) (l : Board) {t : Nat}

def taps (l : Board) (i : Role) (k : Fin 2) : Bank.Line Role :=
  (inputs i k).map fun j => ⟨j.1, ⟨j.2.val, by omega⟩, l.distance j i⟩

def links (l : Board) (i : Role) : Bank.Pair Role := ⟨taps l i 0,taps l i 1⟩

abbrev History := Nat → Role → State 1

def sinks (s : History) : Waves :=
  fun j t => (s t j.1).pins.enabled.getLsbD j.2.val

def past (s : History) (t u : Nat) (i : Role) : Pins :=
  if u ≤ t then (s (t-u) i).pins else {}

def sensed (l : Board) (s : History) (i : Role) (t : Nat) :=
  Bank.sample (links l i) (past s t)

variable (s : History) (i : Role) (k : Fin 2)

theorem high :
    Bank.high (past s t) (taps l i k) ↔ ¬wire l (sinks s) i k t := by
  simp only [Bank.high,List.all_eq_true,taps,List.forall_mem_map,wire,not_exists,
    not_and,Bool.not_eq_true,travel,sinks]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  by_cases e : l.distance j i ≤ t <;> simp [past,e]

theorem levelsOf (x y : Bool) :
    BitVec.ofNat 2 (x.toNat + 2*y.toNat) = rawPair (x=false) (y=false) := by
  cases x <;> cases y <;> simp [rawPair] <;> rfl

theorem lines : sensed l s i t = pinsIn l (sinks s) i t := by
  unfold sensed Bank.sample links pinsIn
  rw [levelsOf]
  have inv (b : Bool) : b = false ↔ ¬b := by cases b <;> simp
  simp only [inv,high,Classical.not_not]

theorem agree (v : History) (same : ∀ u ≤ t, s u = v u) :
    sensed l s i t = sensed l v i t := by
  rw [lines,lines]
  apply pinsCausal
  intro j u le
  unfold sinks
  rw [same u le]

theorem signal_eq (v : ∀ t i, Shows (s t i).pins ((output d l i).1 t) ((output d l i).2 t)) :
    sinks s = expected d l := by
  funext j t
  obtain ⟨r,k⟩ := j
  obtain ⟨_,x,y,_⟩ := v t r
  rcases (by omega : k = 0 ∨ k = 1) with rfl|rfl
  · exact propext x
  exact propext y

end Machine

end Pinwheel.Collective.Flow.Quiet
