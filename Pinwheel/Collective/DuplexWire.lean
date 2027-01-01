import Pinwheel.Collective.DuplexPulse

/-! Simultaneous offers on one public line. The renewal driver pulls only on odd ticks. -/
namespace Pinwheel.Collective.Duplex

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (relay detector Letter out sense slot Board Group Counter plus reserve fixed bus)

variable {ι : Type} {a t n j : Nat} {b : Board a ι} {g : Group ι} {i : ι}

structure Action (ι : Type) where
  offer : ι → Offer
  drop : ι → Pair
  keep : Pair

abbrev States (ι : Type) := ι → Phase

def offers (u : Action ι) (s : States ι) (i : ι) := state (s i) (u.offer i)

def vote (g : Group ι) (u : Action ι) (s : States ι) : Pair :=
  ⟨g.any (fun i => offers u s i == .left), g.any (fun i => offers u s i == .right)⟩

def next (g : Group ι) (u : Action ι) (s : States ι) : States ι :=
  fun i => update (s i) (vote g u s) u.keep (u.drop i)

def strobe (j : Nat) := j == 0 || j == 2

def pull (u : Action ι) (i : ι) (j : Nat) :=
  if strobe j then !key (u.offer i) j else drive (u.drop i) j

def low (b : Board a ι) (g : Group ι) (t : Nat) (u : Action ι) (j : Nat) :=
  marker u.keep j || bus b g (t+j)

open SelfClock (raw)

structure Wired (b : Board a ι) (g : Group ι) (t : Nat) (u : Action ι) : Prop where
  relayY : ∀ i ∈ g, ∀ j < 12, ((b.r i).run.input (t+j)).rawInputs =
    raw (!(pull u i j || out (b.d i).run (t+j))) (strobe j)
  detectY : ∀ i ∈ g, ∀ j < 12, ((b.d i).run.input (t+j)).rawInputs =
    raw (!(pull u i j || out (b.d i).run (t+j))) (!low b g t u j)

variable {s : States ι} {u : Action ι}

theorem Wired.listen (z : Wired b g t u)
    (member : i ∈ g) (on : On detector (b.d i).run t (point (s i)) n)
    (j : Nat) (lt : j < 12) :
    relay.matchAt (b.r i).run (t+j) =
      sense (sample (offers u s i) j) (out (b.r i).run (t+j)) := by
  unfold Profile.matchAt
  rw [z.relayY i member j lt, Inhibit.high]
  by_cases h : j = 0
  · subst j
    rw [Nat.add_zero,(both (s i) on).1]
    simp [strobe,pull,key,sense,sample,offers,state]
    split <;> simp_all
  by_cases h' : j = 2
  · subst j
    rw [(both (s i) on).2]
    simp [strobe,pull,key,sense,sample,offers,state]
    split <;> simp_all
  simp [strobe,key,sense,sample,show (j == 0) = false by simp [h],
    show (j == 2) = false by simp [h']]

theorem shared (trace : ∀ i ∈ g, ∀ j < 12, out (b.r i).run (t+j) =
    pulse (offers u s i) j) :
    ∀ j < 12, low b g t u j = gate (vote g u s) u.keep j := by
  intro j lt
  apply Bool.eq_iff_iff.mpr
  simp [low,bus,gate,vote]
  unfold pulse at trace
  grind

theorem Wired.compare (z : Wired b g t u)
    (pulseOn : ∀ j < 12, low b g t u j = gate (vote g u s) u.keep j)
    (i : ι) (member : i ∈ g) (j : Nat) (lt : j < 12) :
    detector.matchAt (b.d i).run (t+j) =
      sense (check (vote g u s) u.keep (u.drop i) j) (out (b.d i).run (t+j)) := by
  unfold Profile.matchAt
  rw [z.detectY i member j lt, Inhibit.low,pulseOn j lt]
  apply Bool.eq_iff_iff.mpr
  simp [sense,check,gate,marker,pull,strobe]
  grind

end Pinwheel.Collective.Duplex
