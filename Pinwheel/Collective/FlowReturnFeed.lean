import Pinwheel.Collective.FlowReturnRow

/-! Use a physical pulse instead of a virtual vote. Keep both real queues and detector states. -/
namespace Pinwheel.Collective.Flow.Return

open Program.StreamingReady Pipeline Cycle Sink Duplex
open Inhibit (relay detector out sense Board Counter plus reserve fixed Prepared exactCredit)
open SelfClock (raw)

variable {g : List Nat} {s : States Nat} {u : Action Nat} {w : List (Action Nat)}
  {a n t k i j m z : Nat} {b : Board a Nat} {ext : Nat → Nat → Bool}
  {r d : Counter Nat}

/-- Only one extra wire. All participant quantifiers range over g. -/
structure Joined (b : Board a Nat) (g : List Nat) (t : Nat) (u : Action Nat)
    (feed : Nat → Bool) : Prop where
  relayY : ∀ i ∈ g, ∀ j < 12, ((b.r i).run.input (t+j)).rawInputs =
    raw (!(pull u i j || out (b.d i).run (t+j))) (Duplex.strobe j)
  detectY : ∀ i ∈ g, ∀ j < 12, ((b.d i).run.input (t+j)).rawInputs =
    raw (!(pull u i j || out (b.d i).run (t+j))) (!(low b g t u j || feed j))

/-- The adapter law proved for either polarity in Return.bridge and Return.call. -/
def Delivers (ext : Nat → Nat → Bool) (k : Nat) :=
  ∀ (v m : Pair) (i j : Nat), (i=k → m.left ∧ m.right) → j < 12 →
    (Duplex.gate v m j || ext i j) = Duplex.gate (addB v (i == k)) m j

/-- Index n is a logical input, with no real contacts. -/
structure InputAt (n k i : Nat) (u : Action Nat) : Prop where
  send : u.offer n = if i = k then .right else .silent
  listen : u.drop n = Duplex.empty
  markers : i = k → u.keep.left ∧ u.keep.right

theorem InputAt.live (atSlot : InputAt n k m u) (h : s n = .live) :
    next (n::g) u s n = .live := by
  simp [next,update,h,atSlot.listen,Duplex.empty]

theorem InputAt.vote (atSlot : InputAt n k m u) (h : s n = .live) :
    Duplex.vote (n::g) u s = addB (Duplex.vote g u s) (m == k) := by
  by_cases e : m = k <;> simp [Duplex.vote,offers,state,h,atSlot.send,Duplex.off,addB,e]
  simp [beq_eq_false_iff_ne.mpr e,show (Offer.silent == Offer.right) = false by rfl]

theorem Joined.relay (z : Joined b g t u (ext m)) (key : i ∈ g)
    (onD : On detector (b.d i).run t (point (s i)) n) (j : Nat) (lt : j < 12) :
    relay.matchAt (b.r i).run (t+j) =
      Inhibit.sense (Duplex.sample (offers u s i) j) (out (b.r i).run (t+j)) := by
  unfold Profile.matchAt
  rw [z.relayY i key j lt, Inhibit.high]
  by_cases h : j = 0
  · subst j
    rw [Nat.add_zero,(both (s i) onD).1]
    simp [Duplex.strobe,pull,Duplex.key,Inhibit.sense,Duplex.sample,offers,state]
    split <;> simp_all
  by_cases q : j = 2
  · subst j
    rw [(both (s i) onD).2]
    simp [Duplex.strobe,pull,Duplex.key,Inhibit.sense,Duplex.sample,offers,state]
    split <;> simp_all
  simp [Duplex.strobe,Duplex.key,Inhibit.sense,Duplex.sample,beq_eq_false_iff_ne.mpr h,
    beq_eq_false_iff_ne.mpr q]

theorem Joined.detect (z : Joined b g t u (ext m))
    (atSlot : InputAt n k m u) (h : s n = .live) (v : Delivers ext k)
    (line : ∀ j < 12, low b g t u j = Duplex.gate (vote g u s) u.keep j)
    (i : Nat) (key : i ∈ g) (j : Nat) (lt : j < 12) :
    detector.matchAt (b.d i).run (t+j) =
      Inhibit.sense (Duplex.check (vote (n::g) u s) u.keep (u.drop i) j) (out (b.d i).run (t+j)) := by
  unfold Profile.matchAt
  rw [z.detectY i key j lt,Inhibit.low,line j lt,v _ _ _ _ atSlot.markers lt,←atSlot.vote h]
  apply Bool.eq_iff_iff.mpr
  simp [Inhibit.sense,Duplex.check,Duplex.gate,marker,pull,Duplex.strobe]
  grind

theorem Joined.step (z : Joined b g t u (ext m))
    (atSlot : InputAt n k m u) (h : s n = .live) (v : Delivers ext k)
    (warm : Ready b g t s (payR u s r) (payD (n::g) u s d))
    (fr : ∀ i ∈ g, 0 < r i) (fd : ∀ i ∈ g, 0 < d i) :
    Ready b g (t+12) (next (n::g) u s) r d := by
  have R (i : Nat) (key : i ∈ g) := Inhibit.realize (relay_table (offers u s i))
    (fr i key) (warm.relays i key) (z.relay (s:=s) key (warm.detectors i key))
  have B := shared (b:=b) (g:=g) (t:=t) (s:=s) (u:=u) (fun i key => (R i key).2)
  have D (i : Nat) (key : i ∈ g) := Inhibit.realize (detector_table (s i) (vote (n::g) u s)
    u.keep (u.drop i)) (fd i key) (warm.detectors i key) (z.detect atSlot h v B i key)
  exact ⟨fun i key => (R i key).1,fun i key => (D i key).1⟩

end Pinwheel.Collective.Flow.Return
