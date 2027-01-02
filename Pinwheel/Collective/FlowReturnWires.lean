import Pinwheel.Collective.FlowReturnFeed

/-! Under the adapter law the connected devices reach the virtual program's exact detector credits. -/
namespace Pinwheel.Collective.Flow.Return

open Program.StreamingReady Pipeline Cycle Sink Duplex
open Inhibit (relay detector out sense Board Counter plus reserve fixed Prepared exactCredit)
open SelfClock (raw)

variable {g : List Nat} {s : States Nat} {u : Action Nat} {w : List (Action Nat)}
  {a n t k i j m z : Nat} {b : Board a Nat} {ext : Nat → Nat → Bool}
  {r d : Counter Nat}

def connected (b : Board a Nat) (g : List Nat) (ext : Nat → Nat → Bool)
    (t m : Nat) : List (Action Nat) → Prop
  | [] => True
  | u::w => Joined b g t u (ext m) ∧ connected b g ext (t+12) (m+1) w

def oneAt (n k m : Nat) : List (Action Nat) → Prop
  | [] => True
  | u::w => InputAt n k m u ∧ oneAt n k (m+1) w

/-- Every preparation and connection is for a real device. -/
structure Installed (b : Board a Nat) (g : List Nat) (ext : Nat → Nat → Bool)
    (t : Nat) (w : List (Action Nat)) : Prop where
  relays : ∀ i ∈ g, Prepared (b.r i) relay t w.length
  detectors : ∀ i ∈ g, Prepared (b.d i) detector t w.length
  wires : connected b g ext t 0 (Duplex.close w)

theorem connected.run (z : connected b g ext t m w) (rule : oneAt n k m w)
    (port : Delivers ext k) (onN : s n = .live)
    (warm : Ready b g t s (plus (play (n::g) s w).relayHits r)
      (plus (play (n::g) s w).detectorHits d))
    (fr : ∀ i ∈ g, 0 < r i) (fd : ∀ i ∈ g, 0 < d i) :
    Ready b g (t+12*w.length) (play (n::g) s w).finish r d := by
  induction w generalizing m s t
  · unfold plus at warm
    simpa [play] using warm
  rename_i u w ih
  obtain ⟨a,tail⟩ := z
  obtain ⟨e,rest⟩ := rule
  let x := play (n::g) (next (n::g) u s) w
  have ready : Ready b g t s (payR u s (plus x.relayHits r))
      (payD (n::g) u s (plus x.detectorHits d)) := by
    simp only [play] at warm
    unfold plus payR payD at *
    simpa [x,Nat.add_assoc] using warm
  have go := a.step e onN port ready (fun i key => Nat.add_pos_right _ (fr i key))
    (fun i key => Nat.add_pos_right _ (fd i key))
  have doneAt := ih tail rest (e.live onN) go
  simpa [Nat.mul_succ,play,Nat.add_assoc,Nat.add_comm 12] using doneAt

theorem Installed.final (z : Installed b g ext t w)
    (code : oneAt n k 0 (Duplex.close w)) (port : Delivers ext k) :
    let x := play (n::g) initial w
    Ready b g (Duplex.stop t w.length) initial
      (reserve w.length x.relayHits) (reserve w.length x.detectorHits) := by
  have warm : Ready b g t initial (fixed w.length) (fixed w.length) :=
    ⟨fun i key => (z.relays i key).waiting, fun i key => (z.detectors i key).waiting⟩
  have R := exactCredit (fun i => (Duplex.price (n::g) initial w i).1)
  have D := exactCredit (fun i => (Duplex.price (n::g) initial w i).2)
  have go := z.wires.run (s:=initial) (r:=reserve w.length (play (n::g) initial w).relayHits)
    (d:=reserve w.length (play (n::g) initial w).detectorHits) code port rfl
    (by rw [Duplex.closed,R,D]; exact warm) (fun _ _ => Nat.succ_pos _) (fun _ _ => Nat.succ_pos _)
  rw [Duplex.closed,show (Duplex.close w).length=w.length+1 by simp [Duplex.close]] at go
  exact go

structure Emits (b : Board a Nat) (g : List Nat) (t z : Nat) : Prop where
  finish : ∀ i ∈ g, Signal.Finish (b.d i).run (Duplex.stop t z) (Signal.base t z) z
  tail : ∀ i ∈ g, Signal.Tail (b.d i).image 2 8
  no : ∀ i ∈ g, ∀ j ≥ Signal.base t z, ((b.d i).run.input j).command ≠ 3

theorem Installed.emits (z : Installed b g ext t w)
    (code : oneAt n k 0 (Duplex.close w)) (port : Delivers ext k)
    (finish : Emits b g t w.length) :
    Signal.Pulses g (Signal.track b) (Signal.label (n::g) w)
      (Signal.origin t w.length 0) 12 12 := by
  intro i key j e
  have after := (z.final code port).detectors i key
  have h := (finish.finish i key).emit after (by unfold Signal.base Inhibit.endTX; omega)
    (finish.tail i key)
  have lo : Signal.base t w.length ≤ j := by unfold Signal.origin at e; omega
  have v := h.observe (finish.tail i key).idle (fun u y => finish.no i key u (by omega)) lo
  unfold Signal.track Signal.origin Signal.label
  rw [v]
  omega

end Pinwheel.Collective.Flow.Return
