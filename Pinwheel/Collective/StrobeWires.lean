import Pinwheel.Collective.StrobePulses

/-! Three copies of each veto, consumed by actual input lines. A second
bank of arbitrary size may deny access independently at each step. -/
namespace Pinwheel.Collective.Strobe

open Program.StreamingReady Pipeline
open Feedback.Drain (Fell)
open Remoteness (Bits)
open Alignment (Provider Duplex pin strobe)
open Feedback.PairClock (pack)

def plan (n : Nat) : Bits Nat :=
  fun j => decide (j < n) || decide ((j-n)%2 = 1)

def pay (n : Nat) (s : Provider bus) : Bits Nat :=
  fun j => s.offer j || decide (n ≤ j)

def permission (owners : List (Provider bus)) : Bits Nat :=
  fun j => owners.all fun s => s.offer j

/-- An owner with no opinion transmits a one at the data strobe. -/
def Owners (owners : List (Provider bus)) (t n : Nat) :=
  ∀ s ∈ owners, Sends s t (3*n+2) (pay n s)

def offerWire (owners : List (Provider bus)) (i : Nat) (d : Provider bus → Nat) :=
  owners.all fun s => pin s.source (i-d s)

def down (node : V → Chip bus) (i : Nat) (p : V → Fin 3) (d : V → Nat) : Bits V :=
  fun w => ((node w).run.state (i-d w)).pins.enabled[(p w).val]

variable {V : Type} {bus t f i j n k m : Nat} {node : V → Chip bus}
variable {s : Provider bus} {owners : List (Provider bus)} {b : Bool}

theorem Owners.shows (auth : Owners owners t n) (lt : j < 3*n+2)
    {d : Provider bus → Nat} (lag : ∀ s, d s ≤ 6) :
    offerWire owners (t+8*j) d = (permission owners j || decide (n ≤ j)) := by
  rw [Bool.eq_iff_iff, offerWire, permission, List.all_eq_true, Bool.or_eq_true, List.all_eq_true]
  by_cases data : j < n
  · simp only [decide_eq_false (by omega : ¬n ≤ j), Bool.false_eq_true, or_false]
    exact forall_congr' fun s => forall_congr' fun mem => by rw [(auth _ mem).presents lt _ (lag s), pay, decide_eq_false (by omega), Bool.or_false]
  simp only [decide_eq_true (by omega : n ≤ j), or_true, iff_true]
  intro s mem; rw [(auth s mem).presents lt _ (lag s), pay, decide_eq_true (by omega), Bool.or_true]

theorem Seen.down {x} (obs : Seen node t x) (p : V → Fin 3)
    {d : V → Nat} (lag : ∀ w, d w ≤ 4) : Strobe.down node t p d = x := by
  have value : ∀ b : Bool, ∀ q : Fin 3, (showBit veto b).enabled[q.val] = b := by decide +kernel
  funext w; rw [Strobe.down, obs w _ (lag w), value]

theorem released {p : V → Fin 3}
    {d : V → Nat} (lag : ∀ w, d w ≤ 4) (free : ∀ w, Released (node w).run t) :
    down node t p d = fun _ => false := by
  have off : ∀ q : Fin 3, ({} : Pins).enabled[q.val] = false := by decide +kernel
  funext w; rw [down, free w _ (lag w), off]

def update (ports : V → List (Provider bus)) (next : V → List V)
    (j : Nat) (x : Bits V) : Bits V :=
  fun v => permission (ports v) j && !(next v).any x

structure Wires (node : V → Chip bus) (s : Provider bus) (ports : V → List (Provider bus))
    (next : V → List V) (seed : Bits V) (t n : Nat) : Prop where
  clock : Sends s t (3*n+2) (plan n)
  owners : ∀ v, Owners (ports v) t n
  launch : ∀ v, ∃ f, Launch veto (node v).run f n ∧ f+lead (seed v) = t
  lines : ∀ v, ∃ p, ∀ i, ∃ d e, (∀ w, d w ≤ 4) ∧ (∀ a, e a ≤ 6) ∧
    ((node v).run.input i).rawInputs =
      pack (offerWire (ports v) i e && !(next v).any (down node i p d)) (shorted s i)
  last : ∀ v, Alignment.Final (node v).run (startClear t n)

variable {ports : V → List (Provider bus)} {next : V → List V} {seed : Bits V}

theorem Wires.gated (net : Wires node s ports next seed t n) (v : V) :
    Gated (node v).run (shorted s) := by
  obtain ⟨p,line⟩ := net.lines v; intro i low
  obtain ⟨d,e,_,_,wire⟩ := line i; rw [packed wire, low, Bool.and_false]

theorem Wires.mid (net : Wires node s ports next seed t n) (v : V) (le : j ≤ n) :
    contact (node v).run (t+8*(n+2*j)) = false := by
  apply net.gated; rw [net.clock.shorted.point _ (by omega)]
  simp [plan]

theorem Wires.pulse (net : Wires node s ports next seed t n) (v : V) (lt : j < n) {x}
    (obs : Seen node (t+8*j) x) : contact (node v).run (t+8*j) = update ports next j x v := by
  obtain ⟨p,line⟩ := net.lines v; obtain ⟨d,e,a,b,wire⟩ := line (t+8*j)
  rw [packed wire, obs.down p a, (net.owners _).shows (by omega) b, net.clock.shorted.point _ (by omega)]
  simp [update,plan,lt,Nat.not_le.mpr lt]

theorem Wires.clear (net : Wires node s ports next seed t n) (v : V) (le : j ≤ n)
    (off : ∀ w, Released (node w).run (startClear t n+16*j)) :
    contact (node v).run (startClear t n+16*j) := by
  rw [show startClear t n+16*j = t+8*(n+2*j+1) by unfold startClear; omega] at off ⊢
  obtain ⟨p,line⟩ := net.lines v; obtain ⟨d,e,a,b,wire⟩ := line (t+8*(n+2*j+1))
  rw [packed wire, released a off, (net.owners _).shows (by omega) b, net.clock.shorted.point _ (by omega)]
  simp [plan]; omega

theorem Wires.between (net : Wires node s ports next seed t n) (v : V) (lt : j < n) :
    Silent (node v).run (startClear t n+16*j+1) (startClear t n+16*(j+1)) := by
  intro i lo hi; unfold startClear at lo hi
  rcases Nat.lt_trichotomy i (t+8*(n+2*(j+1))) with a|rfl|a
  · exact (net.gated v).gap net.clock.shorted (j := n+2*j+1) (by omega) _ (by omega) (by omega)
  · exact net.mid v (by omega)
  exact (net.gated v).gap net.clock.shorted (j := n+2*(j+1)) (by omega) _ (by omega) (by omega)

theorem Wires.board (net : Wires node s ports next seed t n) :
    Board node t n (update ports next) seed := by
  refine ⟨?_,?_,?_,fun j lt x obs v => net.pulse v lt obs,
    fun j le off v => net.clear v le off,fun v _ lt => net.between v lt,net.last⟩
  · intro v; obtain ⟨f,start,eq⟩ := net.launch v
    exact ⟨f,start,eq,(net.gated v).start net.clock.shorted (by omega) eq⟩
  · intro v j le; exact (net.gated v).gap net.clock.shorted (by omega)
  intro v; exact net.mid v (Nat.zero_le _)

end Pinwheel.Collective.Strobe
