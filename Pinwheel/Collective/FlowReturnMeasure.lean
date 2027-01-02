import Pinwheel.Collective.DuplexAddress
import Pinwheel.Collective.FlowReturnChain

/-! Connect an arbitrary address-dependent vote to the existing meter. -/
namespace Pinwheel.Collective.Flow.Return

open Program.StreamingReady Pipeline Cycle Sink Duplex
open Inhibit (relay detector out sense Board Counter plus reserve fixed Prepared exactCredit)
open SelfClock (raw)

variable {g : List Nat} {s : States Nat} {u : Action Nat} {w : List (Action Nat)}
  {a n t k i j m z : Nat} {b : Board a Nat} {ext : Nat → Nat → Bool}
  {r d : Counter Nat}
variable {p : Program} {h : Execution a p} {mask : Nat → Pair}
open Inhibit (bus slot)

/-- Include the same incoming drive at the meter and detector taps. -/
def readAt (b : Board a Nat) (g : List Nat) (h : Execution a p) (ext : Nat → Nat → Bool)
    (mask : Nat → Pair) (t m : Nat) : List (Action Nat) → Prop
  | [] => ∀ j < 14, ∃ y, (h.input (t+j)).rawInputs = raw y false
  | u::w => (∀ j < 12, (h.input (t+j)).rawInputs =
      raw (!(low b g t u j || ext m j)) (Duplex.select (mask t) j)) ∧
    readAt b g h ext mask (t+12) (m+1) w

theorem Joined.line (b0 : Joined b g t u (ext m))
    (atSlot : InputAt n k m u) (hn : s n = .live) (v : Delivers ext k)
    (warm : Ready b g t s (payR u s r) (payD (n::g) u s d))
    (fr : ∀ i ∈ g, 0 < r i) (j : Nat) (lt : j < 12) :
    (low b g t u j || ext m j) = Duplex.gate (vote (n::g) u s) u.keep j := by
  have R (i : Nat) (key : i ∈ g) := Inhibit.realize (relay_table (offers u s i))
    (fr i key) (warm.relays i key) (b0.relay (s:=s) key (warm.detectors i key))
  have B := shared (b:=b) (g:=g) (t:=t) (s:=s) (u:=u) (fun i key => (R i key).2)
  rw [B j lt,atSlot.vote hn,v _ _ _ _ atSlot.markers lt]

theorem readAt.wire (z : connected b g ext t m (Duplex.close w))
    (rule : oneAt n k m (Duplex.close w)) (port : Delivers ext k)
    (read : readAt b g h ext mask t m w) (onN : s n = .live)
    (warm : Ready b g t s (plus (play (n::g) s w).relayHits r)
      (plus (play (n::g) s w).detectorHits d))
    (fr : ∀ i ∈ g, 0 < r i) (fd : ∀ i ∈ g, 0 < d i) :
    Meter.Reads relay h t (signals mask t (play (n::g) s w).words) := by
  induction w generalizing m s t
  · intro j lt
    simp [play,signals] at lt
    obtain ⟨y,pins⟩ := read j lt
    rw [Profile.matchAt,pins,Inhibit.high]
    simp only [play,signals,List.getElem_replicate]
    rfl
  rename_i u w ih
  simp only [Duplex.close,List.cons_append,connected] at z
  simp only [Duplex.close,List.cons_append,oneAt] at rule
  obtain ⟨a,tail⟩ := z
  obtain ⟨e,rest⟩ := rule
  obtain ⟨line,watch⟩ := read
  let x := play (n::g) (next (n::g) u s) w
  have ready : Ready b g t s (payR u s (plus x.relayHits r))
      (payD (n::g) u s (plus x.detectorHits d)) := by
    simp only [play] at warm
    unfold plus payR payD at *
    simpa [x,Nat.add_assoc] using warm
  have pulse := a.line e onN port ready (fun i key => Nat.add_pos_right _ (fr i key))
  have go := a.step e onN port ready (fun i key => Nat.add_pos_right _ (fr i key))
    (fun i key => Nat.add_pos_right _ (fd i key))
  intro j hi
  simp only [play,signals] at hi ⊢
  have len : (slot (Duplex.bit (mask t) (vote (n::g) u s))).length = 12 := by simp [slot]
  by_cases lt : j < 12
  · rw [Profile.matchAt,line j lt,Inhibit.high,pulse j lt,sample_vote,
      List.getElem_append_left (by omega)]
    simp [slot]
  rw [List.getElem_append_right (by omega)]
  simp only [len]
  rw [show t+j=t+12+(j-12) by omega]
  exact ih tail rest watch (e.live onN) go _ (by rw [List.length_append] at hi; omega)

/-- The query has finished by the blank. During drain use the
actual bus at the interleaved meter samples. -/
structure Reader (b : Board a Nat) (g : List Nat) (h : Execution a p)
    (ext : Nat → Nat → Bool) (mask : Nat → Pair) (t : Nat) (w : List (Action Nat)) : Prop where
  start : ∃ f, Meter.Start relay h f (w.length+1) ∧ f+2 ≤ t ∧
    ∀ j, f+2 ≤ j → j < t → relay.matchAt h j = false
  observe : readAt b g h ext mask t 0 w
  drain : ∀ k ≤ w.length, let j := Duplex.stop t w.length+2+k*4
    (h.input j).rawInputs = raw (!bus b g j) true

theorem Reader.edge (q : Reader b g h ext mask t w)
    (z : Installed b g ext t w) (code : oneAt n k 0 (Duplex.close w)) (port : Delivers ext k)
    (clear : Clear b g (Duplex.stop t w.length) w.length)
    (still : Still b g (Duplex.stop t w.length) w.length) :
    let m := total mask t (play (n::g) initial w).words
    m ≤ w.length ∧ Cadence.Edge h (t+2) (stamp t w.length m) := by
  have R := exactCredit (fun i => (Duplex.price (n::g) initial w i).1)
  have D := exactCredit (fun i => (Duplex.price (n::g) initial w i).2)
  have active := readAt.wire (s:=initial) (r:=reserve w.length (play (n::g) initial w).relayHits)
    (d:=reserve w.length (play (n::g) initial w).detectorHits) z.wires code port q.observe rfl
    (by rw [R,D]; exact ⟨fun i y => (z.relays i y).waiting,fun i y => (z.detectors i y).waiting⟩)
    (fun _ _ => Nat.succ_pos _) (fun _ _ => Nat.succ_pos _)
  have ready := z.final code port
  obtain ⟨f,cfg,lead,pre⟩ := q.start
  have y := meter_sum mask t (play (n::g) initial w).words
  rw [Duplex.size] at y
  have on : relay.Live h t 0 (w.length+1) := cfg.atData (Nat.succ_pos _) lead pre
  rw [←y.1,Nat.add_assoc] at on
  obtain ⟨go,silent⟩ := Meter.consume (Nat.succ_pos _) active on
  change relay.Live h _ (act 4 _ _) _ at go
  rw [y.2.1,y.2.2,←Nat.add_assoc] at go
  rw [y.2.2,←Nat.add_assoc] at silent
  have terms : Dots h (Duplex.stop t w.length+2) (total mask t (play (n::g) initial w).words) := by
    intro i lo
    have e : i ≤ w.length := by omega
    have pin := q.drain i e
    rw [Profile.matchAt,pin,Inhibit.high,clear.gap still ready i e]
    rfl
  have doneAt := dotted go cfg.halt terms
  exact ⟨by omega,doneAt.stop,Histogram.Silent.join silent doneAt.before,doneAt.rest⟩

end Pinwheel.Collective.Flow.Return
