import Pinwheel.Collective.DuplexWire

/-! One twelve-tick slot, two answers. The earlier answer can change detector state only after both offers. -/
namespace Pinwheel.Collective.Duplex

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (relay detector Letter out sense slot Board Group Counter plus reserve fixed bus)

variable {ι : Type} {a t n j : Nat} {b : Board a ι} {g : Group ι} {i : ι}
  {s : States ι} {u : Action ι} {r d : Counter ι} {w v : List (Action ι)}

structure Ready (b : Board a ι) (g : Group ι) (t : Nat) (s : States ι) (r d : Counter ι) : Prop where
  relays : ∀ i ∈ g, On relay (b.r i).run t idle (r i)
  detectors : ∀ i ∈ g, On detector (b.d i).run t (point (s i)) (d i)

def payR (u : Action ι) (s : States ι) (r : Counter ι) : Counter ι :=
  fun i => (offers u s i != .silent).toNat+r i

def payD (g : Group ι) (u : Action ι) (s : States ι) (d : Counter ι) : Counter ι :=
  fun i => (off (next g u s i)).toNat+d i

structure Seen (b : Board a ι) (g : Group ι) (t : Nat) (u : Action ι) (s : States ι) : Prop where
  relays : ∀ i ∈ g, ∀ j < 12, out (b.r i).run (t+j) = pulse (offers u s i) j
  detectors : ∀ i ∈ g, ∀ j < 12, out (b.d i).run (t+j) = trace (s i) (next g u s i) j
  publicLine : ∀ j < 12, low b g t u j = gate (vote g u s) u.keep j

theorem execute (z : Wired b g t u)
    (warm : Ready b g t s (payR u s r) (payD g u s d))
    (fr : ∀ i ∈ g, 0 < r i) (fd : ∀ i ∈ g, 0 < d i) :
    Ready b g (t+12) (next g u s) r d ∧ Seen b g t u s := by
  have R (i : ι) (key : i ∈ g) := Inhibit.realize (relay_table (offers u s i))
    (fr i key) (warm.relays i key) (z.listen (s:=s) key (warm.detectors i key))
  have B := shared (b:=b) (g:=g) (t:=t) (s:=s) (u:=u) (fun i key => (R i key).2)
  have D (i : ι) (key : i ∈ g) := Inhibit.realize (detector_table (s i) (vote g u s)
    u.keep (u.drop i)) (fd i key) (warm.detectors i key) (z.compare B i key)
  exact ⟨⟨fun i key => (R i key).1,fun i key => (D i key).1⟩,
    fun i key => (R i key).2,fun i key => (D i key).2,B⟩

theorem Seen.answer (h : Seen b g t u s) :
    Pair.mk (bus b g (t+4)) (bus b g (t+6)) = vote g u s := by
  have a := h.publicLine 4 (by decide)
  have c := h.publicLine 6 (by decide)
  simp [low,marker,gate] at a c
  rw [a,c]

end Pinwheel.Collective.Duplex
