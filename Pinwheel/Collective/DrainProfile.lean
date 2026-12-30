import Pinwheel.Collective.Drain
import Pinwheel.Collective.ProfilePC
import Pinwheel.Collective.WaitClock

/-! One Ready profile through its final high, fetch and idle.
The logical counter can reach zero while the hardware remaining
register still contains one. -/
namespace Pinwheel.Collective.Feedback.Drain

open Cycle Program.StreamingReady Pipeline PairClock

abbrev Engine := Program.StreamingReady.State

def Idle (p : Program) (v : Engine a) :=
  (v.phase = .completed ∨ v.phase = .free) ∧ v.pins = p.idle

def Fetch (v : Engine a) (pc : BitVec 7 := 2) := v.phase = .fetch ∧ v.pc = pc ∧ v.pins = {}

def Tracks (p : Program) (d : Profile) (v : Engine a) (q n : Nat) (j : BitVec 7 := 1) :=
  if 0 < n ∨ d.lo.val+2 < q then d.live v q n ∧ v.pc = j
  else if q = d.lo.val+2 then Fetch v (j+1) else Idle p v

variable {a t q n : Nat} {p : Program} {h : Execution a p} {v : Engine a} {d : Profile}

def Fell (h : Execution a p) (t : Nat) :=
  (h.state t).phase.busy ∧ (h.state (t+1)).phase = .completed

theorem Fetch.done {j : BitVec 7} (cut : Fetch (h.state t) j) (row : p.fetch j.toNat = some .halt) :
    Fell h t ∧ Idle p (h.state (t+1)) := by
  obtain ⟨pin,ph⟩ := Comparison.halts (h := h) (pc := j) (t := t) ⟨cut.1,cut.2.1⟩ row
  exact ⟨⟨by simp [cut.1,Phase.busy],ph⟩,Or.inl ph,pin⟩

theorem Idle.staysIdle (off : Idle p (h.state t)) (no : (h.input t).command ≠ 3) :
    Idle p (h.state (t+1)) := by
  have rest := idleAfter (h := h) off.1 off.2 (f := t+1)
    (fun i lo hi => by rwa [show i = t by omega]) (by omega)
  exact ⟨rest.2,rest.1⟩

theorem Tracks.pins {b : Bool} (ok : Tracks p d v q n) (idle : p.idle = drain b) :
    v.pins = drain (openAt d b q n) := by
  unfold Tracks at ok
  cases n
  · simp only [Nat.lt_irrefl,false_or] at ok
    split at ok
    · rename_i hi
      simp [ok.1.2.2.2.2.2, openAt, drain, Profile.releases, show q ≠ d.lo.val+2 by omega,
        show ¬q ≤ d.lo.val+2 by omega, show ¬q < d.lo.val+2 by omega]
    split at ok
    · rename_i eq
      simp [openAt,eq,drain,ok.2.2]
    rename_i ne
    simp [openAt,beq_eq_false_iff_ne.mpr ne,show q < d.lo.val+2 by omega,ok.2,idle]
  simp only [Nat.zero_lt_succ, true_or, if_true] at ok
  exact ok.1.2.2.2.2.2

theorem lastEnter {j : BitVec 7} (live : d.live (h.state (t+2)) 0 1)
    (pc : (h.state (t+2)).pc = j) (mark : d.matchAt h t = true) :
    Tracks p d (h.state (t+3)) (d.stride-1) 0 j := by
  rw [ticking h (running live)]
  obtain ⟨op,_,ph,rem,_,pins⟩ := live
  unfold Profile.matchAt Profile.guard at mark
  unfold Tracks
  rw [if_pos (Or.inr (by unfold Profile.stride; omega))]
  simp [Profile.live,clock,engine,op,ph,pc,pins,Profile.down,Profile.stage,Profile.stride,
    Profile.releases,Profile.instruction,State.waitReady,Instruction.guard,Instruction.isStream,
    sampling,mark,State.enterHigh,State.captureData,Instruction.cell,Profile.guard] at rem ⊢
  grind

theorem lastHigh {j : BitVec 7} (live : d.live (h.state t) q 0)
    (pc : (h.state t).pc = j) (hi : d.lo.val+2 < q) :
    Tracks p d (h.state (t+1)) (q-1) 0 j := by
  rw [ticking h (running live)]
  obtain ⟨op,lim,ph,rem,cd,pins⟩ := live
  rw [Profile.stage, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at ph
  rw [Profile.down, if_neg (by omega)] at cd
  rw [if_pos (by omega)] at rem
  by_cases eq : q = d.lo.val+3
  · subst q
    have zero : (h.state t).countdown = 0#8 := BitVec.eq_of_toNat_eq (by simpa using cd)
    simp [Tracks,Fetch,clock,engine,op,ph,pc,zero,Profile.instruction,rem,Instruction.isStream,
      Instruction.cell,State.lastCell,Program.Streaming.Cell.basePins,held]
  have nz : (h.state t).countdown ≠ 0#8 := by
    intro z
    simp [z] at cd
    omega
  have sub := BitVec.toNat_sub_of_le (x := (h.state t).countdown) (y := 1#8)
    (by change 1 ≤ (h.state t).countdown.toNat; omega)
  unfold Tracks
  rw [if_pos (Or.inr (by omega))]
  simp [Profile.live,clock,engine,op,ph,pc,nz,sub,cd,rem,pins,Profile.stage,Profile.down,Profile.releases]
  grind

private theorem zeroStep (ok : Tracks p d (h.state t) q 0) (row : p.fetch 2 = some .halt)
    (no : (h.input t).command ≠ 3) : Tracks p d (h.state (t+1)) (q-1) 0 := by
  simp only [Tracks,Nat.lt_irrefl,false_or] at ok
  split at ok
  · exact lastHigh ok.1 ok.2 ‹_›
  have less : q-1 < d.lo.val+2 := by omega
  unfold Tracks
  rw [if_neg (by omega), if_neg (by omega)]
  split at ok
  · exact (Fetch.done ok row).2
  exact Idle.staysIdle ok no

private theorem credit {x : Bool} (pos : 0 < debit q n x) :
    (q == 0 && x).toNat + debit q n x = n := by
  cases q <;> cases x <;> simp [debit] at pos ⊢
  omega

theorem Tracks.step (ok : Tracks p d (h.state (t+2)) q n) (row : p.fetch 2 = some .halt)
    (no : (h.input (t+2)).command ≠ 3) :
    Tracks p d (h.state (t+1+2)) (tick d.stride q (fire n (d.matchAt h t)))
      (debit q n (d.matchAt h t)) := by
  by_cases z : n = 0
  · subst n
    simpa [tick,fire,debit] using zeroStep ok row no
  rw [Tracks, if_pos (Or.inl (by omega))] at ok
  rw [show fire n (d.matchAt h t) = d.matchAt h t by cases n <;> simp_all [fire]]
  by_cases pos : 0 < debit q n (d.matchAt h t)
  · rw [Tracks,if_pos (Or.inl pos)]
    refine ⟨Profile.advance pos ?_,stays ok.1 (by omega) ok.2⟩
    rw [credit pos]
    exact ok.1
  have last : q = 0 ∧ n = 1 ∧ d.matchAt h t = true := by
    unfold debit at pos
    split at pos
    · rename_i hit
      obtain ⟨zq,hx⟩ := Bool.and_eq_true_iff.mp hit
      exact ⟨beq_iff_eq.mp zq, by omega,hx⟩
    omega
  obtain ⟨rfl,rfl,hit⟩ := last
  rw [hit]
  exact lastEnter ok.1 ok.2 hit

private theorem prior (busy : (h.state (t+1)).phase.busy) (no : (h.input t).command ≠ 3) :
    (h.state t).phase.busy := by
  obtain ⟨cold,warm⟩ := h.runtime t
  rw [h.transition] at busy
  simp only [Program.StreamingReady.step,cold,Bool.false_eq_true,if_false,Bool.and_eq_true,beq_iff_eq,warm,no,
    false_and] at busy
  split at busy
  · simp [State.release,Phase.busy] at busy
  cases ph : (h.state t).phase <;> first | rfl | simp [clock,engine,ph,Phase.busy] at busy

theorem Fell.priorBusy {f : Nat} (done : Fell h f)
    (no : ∀ i, t ≤ i → i < f → (h.input i).command ≠ 3) (le : t ≤ f) :
    (h.state t).phase.busy := by
  suffices ∀ j, t ≤ j → (h.state j).phase.busy →
      (∀ i, t ≤ i → i < j → (h.input i).command ≠ 3) → (h.state t).phase.busy from
    this _ le done.1 no
  intro j lo
  induction lo
  · exact fun b _ => b
  rename_i j bound ih
  intro b safe
  exact ih (prior b (safe _ bound (by omega))) (fun i x y => safe i x (by omega))

end Pinwheel.Collective.Feedback.Drain
