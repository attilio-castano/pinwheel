import Pinwheel.Collective.ChoiceSequence
import Pinwheel.Collective.ProfilePC

/-! Exact two-stream accounting from a pair of Ready histories.
Allow different positive reserves on the two guards. At a raw time
t the profile describes t+2, including information in flight. -/
namespace Pinwheel.Collective.Feedback.Weight

open Cycle Program.StreamingReady Pipeline PairClock

structure Balance {a : Nat} {p d : Program} (h : Pair a p d) (t : Nat) (s : Joint)
    (l r : Nat) : Prop where
  left : c.live (h.left.state (t+2)) s.qc l
  right : e.live (h.right.state (t+2)) s.qe r
  pcC : (h.left.state (t+2)).pc = 1
  pcE : (h.right.state (t+2)).pc = 1
  u : (h.left.state t).pins = drain s.u
  v : (h.right.state t).pins = drain s.v
  nextU : (h.left.state (t+1)).pins = drain s.nextU
  nextV : (h.right.state (t+1)).pins = drain s.nextV

variable {a t l r : Nat} {p d : Program} {h : Pair a p d} {s : Joint} {x : Bool}
  {w : List Bool}

private theorem left_test : ∀ b i, c.guard.matches (pack b i) = (!b && !i) := by
  decide +kernel

private theorem right_test : ∀ b i, e.guard.matches (pack b i) = (!b && i) := by
  decide +kernel

theorem Balance.tick (ok : Balance h t s (hit false s x + l) (hit true s x + r))
    (line : Wired h t x) (pl : 0 < l) (pr : 0 < r) :
    Balance h (t+1) (step s x) l r := by
  have cl : c.matchAt h.left t = (!x && !s.v) := by
    rw [Profile.matchAt, line.1, ok.v, resolve, left_test]
  have er : e.matchAt h.right t = (!x && s.u) := by
    rw [Profile.matchAt, line.2, ok.u, resolve, right_test]
  refine ⟨?_,?_,stays ok.left (by omega) ok.pcC, stays ok.right (by omega) ok.pcE,
    ok.nextU,ok.nextV,ok.left.2.2.2.2.2,ok.right.2.2.2.2.2⟩
  · change c.live _ (Cycle.tick 6 s.qc (!x && !s.v)) l
    rw [← cl]
    apply Profile.advance pl
    rw [cl]
    simpa [hit, Bool.and_assoc] using ok.left
  change e.live _ (Cycle.tick 11 s.qe (!x && s.u)) r
  rw [← er]
  apply Profile.advance pr
  rw [er]
  simpa [hit, Bool.and_assoc] using ok.right

theorem Balance.four
    (ok : Balance h t s (events false s x + l) (events true s x + r))
    (i₀ : Wired h t x) (i₁ : Wired h (t+1) x)
    (i₂ : Wired h (t+2) x) (i₃ : Wired h (t+3) false)
    (pl : 0 < l) (pr : 0 < r) :
    Balance h (t+4) (slot s x) l r := by
  simp only [events, Nat.add_assoc] at ok
  have one := ok.tick i₀ (by omega) (by omega)
  have two := one.tick i₁ (by omega) (by omega)
  have three := two.tick i₂ (by omega) (by omega)
  exact three.tick i₃ pl pr

theorem Balance.stream (ok : Balance h t s (charge false s w + l) (charge true s w + r))
    (line : Symbols h t w) (pl : 0 < l) (pr : 0 < r) :
    Balance h (t+4*w.length) (run s w) l r ∧ read h t w.length = taps s w := by
  induction w generalizing t s
  · exact ⟨by simpa [charge,run] using ok,rfl⟩
  rename_i b bs ih
  obtain ⟨i₀,i₁,i₂,i₃,tail⟩ := line
  simp only [charge, Nat.add_assoc] at ok
  have next := ok.four i₀ i₁ i₂ i₃ (by omega) (by omega)
  obtain ⟨out,scan⟩ := ih next tail
  rw [List.length_cons, Nat.mul_succ, show t + (4*bs.length+4) = t+4+4*bs.length by omega]
  refine ⟨out, ?_⟩
  rw [PairClock.read, ok.u, resolve, taps, scan]

private theorem launch {profile : Profile} {engine : Execution a p} {z : Bool}
    (row : Armed profile engine t 0)
    (go : (engine.input t).rawInputs = pack true z) :
    (engine.state (t+4)).pins = {} ∧ (engine.state (t+5)).pins = {} ∧
      profile.live (engine.state (t+4+2)) profile.lo.val (engine.state (t+2)).remaining.toNat := by
  have mark : gate.matches (engine.input t).rawInputs = true := by rw [go]; cases z <;> rfl
  have pos : 0 < (engine.state (t+2)).remaining.toNat :=
    Nat.lt_of_lt_of_le (Nat.succ_pos _) row.fuel
  exact Profile.startup (t := t) (Profile.beginStream row.row row.wait row.phase row.pc rfl pos mark) pos

theorem startBalance (left : Armed c h.left t 0) (right : Armed e h.right t 0)
    (go : Wired h t true) :
    Balance h (t+4) first (h.left.state (t+2)).remaining.toNat
      (h.right.state (t+2)).remaining.toNat := by
  obtain ⟨u,nu,cl⟩ := launch left go.1
  obtain ⟨v,nv,er⟩ := launch right go.2
  exact ⟨cl,er,startPC left go.1,startPC right go.2,u,v,nu,nv⟩

open Choice.Command

variable {α : Type} {n b j : Nat} (one : α) (others : List α) (ds : List (Choice.Command α n b j))

/-- Read the final state via U. Both counters retain exactly their
declared reserves, with a possible decrement still in flight. -/
theorem program (left : Armed c h.left t 0) (right : Armed e h.right t 0)
    (go : Wired h t true) (line : Symbols h (t+4) (wire one others ds))
    (cl : ((h.left.state (t+2)).remaining.toNat : Int) = expected one others ds false + l)
    (er : ((h.right.state (t+2)).remaining.toNat : Int) = expected one others ds true + r)
    (pl : 0 < l) (pr : 0 < r) :
    Balance h (t+4+4*(9+n*ds.length)) (phase (finish one others ds 0)) l r ∧
    (PairClock.read h (t+4) (9+n*ds.length)).drop (5+n*ds.length) = signature (finish one others ds 0) := by
  have ready := startBalance left right go
  rw [← charges] at cl er
  rw [show (h.left.state (t+2)).remaining.toNat = charge false first (wire one others ds)+l by omega,
      show (h.right.state (t+2)).remaining.toNat = charge true first (wire one others ds)+r by omega] at ready
  obtain ⟨out,seen⟩ := ready.stream line pl pr
  obtain ⟨endState,answer⟩ := reads one others ds
  rw [← symbols one others ds, seen, ← endState]
  exact ⟨out,answer⟩

end Pinwheel.Collective.Feedback.Weight
