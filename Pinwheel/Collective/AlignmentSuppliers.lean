import Pinwheel.Collective.AlignmentPort

/-! Wired union of arbitrary suppliers within each row. Every provider
receives that row's prefix increments. No inter-row bus for forwarding scores. -/
namespace Pinwheel.Collective.Alignment

open Program.StreamingReady Pipeline Cycle

variable {bus f t m n k i j : Nat} {h : Nat → Stage bus}

structure Panel (bus : Nat) where
  extra : Nat
  supplier : Fin (extra+1) → Provider bus

def Panel.data (s : Panel bus) : Row :=
  fun j => decide (∃ k, (s.supplier k).offer j)

def Panel.wire (s : Panel bus) : Row :=
  fun i => decide (∀ k, pin (s.supplier k).source i)

def Panel.clock (s : Panel bus) := strobe (s.supplier 0).source

def Served (s : Panel bus) (f n : Nat) := ∀ k, Ready (s.supplier k) f n

variable {s : Panel bus}

theorem Served.sends (all : Served s f n) (k) : Send s.wire s.clock f n k 5 true s.data := by
  refine ⟨?_, fun j lt => (all 0).clock lt, ?_, fun j _ => (all 0).sync j⟩
  · intro j lt
    constructor
    · intro i lo hi
      have eq (a) := ((all a).offer lt).body i lo hi
      simp at eq
      rw [Bool.eq_iff_iff]
      simp [Panel.wire, Panel.data, eq]
    exact decide_eq_true fun a => ((all a).offer lt).edge
  intro j le i choice; exact decide_eq_true fun a => (all a).tail _ choice

theorem Served.read (all : Served s f n) (k) (v : Row)
    (tap : ∀ i, ∃ delay, delay ≤ 1 ∧
      ((s.supplier k).source.input i).rawInputs[0] = v (i-delay))
    {d : Bool} (vertical : Vertical v (f+8+8*j) d) (lt : j < n) :
    rx (s.supplier k) f j = d := by
  obtain ⟨delay, small, signal⟩ := tap (f+8+8*j+1)
  rw [(all k).read lt, signal]
  cases d
  · rw [vertical.raised rfl _ (by omega) (by omega)]; rfl
  rw [vertical.quiet rfl _ (by omega) (by omega)]; rfl

structure Network (h : Nat → Stage bus) (ports : Nat → Panel bus) (t m n : Nat) : Prop where
  send : ∀ i, i < m → Served (ports i) (t+8*i) n
  shape : ∀ i, i < m → (h i).positive = true ∧ (h i).late = 5
  worker : ∀ i, i < m → Start (h i).work (t+8*i) n true
  relay : ∀ i, i < m → Start (h i).relay (t+8*i+4) n true
  workInput : ∀ i, i < m → Wired (h i).work (ports i).wire (incoming h i)
  relayInput : ∀ i, i < m → Wired (h i).relay (pin (h i).work) (ports i).clock
  tap : ∀ i, i < m → ∀ k j, ∃ delay, delay ≤ 1 ∧
    (((ports i).supplier k).source.input j).rawInputs[0] = pin (h i).relay (j-delay)

def offers (ports : Nat → Panel bus) : Grid := fun i => (ports i).data

variable {ports : Nat → Panel bus}

theorem Network.circuit (net : Network h ports t m n) : Circuit h (offers ports) m n t := by
  intro i lt
  obtain ⟨pol,late⟩ := net.shape i lt
  rw [pol,late]
  exact ⟨by unfold Range; decide, net.worker i lt, net.relay i lt,
    _,_, net.workInput i lt, net.relayInput i lt, (net.send i lt).sends _⟩

theorem Network.reply (net : Network h ports t m n) (lt : i < m)
    (who : Fin ((ports i).extra+1)) (time : j < n) :
    rx ((ports i).supplier who) (t+8*i) j = stream (offers ports) (i+1) j := by
  have out := (net.circuit.provides (i := i+1) lt).bits _ time
  rw [incoming, show t+8*(i+1) = t+8*i+8 by omega] at out
  exact (net.send i lt).read who _ (net.tap i lt who) out time

theorem Network.solution (net : Network h ports t m n) (lt : i < m)
    (who : Fin ((ports i).extra+1)) (time : j ≤ n) :
    Best (offers ports) (i+1) j (count (rx ((ports i).supplier who) (t+8*i)) j) := by
  suffices count (rx ((ports i).supplier who) (t+8*i)) j = count (stream (offers ports) (i+1)) j by
    rw [this]; exact correct _ _ _
  induction j
  · rfl
  rename_i j ih; rw [count, ih (by omega), net.reply lt who time]; rfl

end Pinwheel.Collective.Alignment
