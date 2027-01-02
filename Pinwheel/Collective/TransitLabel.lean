import Pinwheel.Collective.StrobeGame

/-! One gated clock and arbitrarily many additional owners. The leading
transmitter blanks the last slot, then releases both pins. -/
namespace Pinwheel.Collective.Transit

open Program.StreamingReady Pipeline
open Feedback.Drain (Fell)
open Remoteness (Bits)
open Alignment (Provider Duplex pin strobe)
open Feedback.PairClock (pack)
open Strobe

variable {V E : Type} {bus t f i j n k m : Nat}

structure Lane (bus : Nat) where
  leader : Provider bus
  others : List (Provider bus)

def Lane.primary (s : Lane bus) (n : Nat) : Bits Nat :=
  fun j => s.leader.offer j && decide (j < n)

def Lane.allow (s : Lane bus) : Bits Nat :=
  fun j => s.leader.offer j && permission s.others j

def Lane.level (s : Lane bus) (i : Nat) (lag : Provider bus → Nat) :=
  shorted s.leader i && offerWire s.others i lag

structure Served (s : Lane bus) (t n : Nat) : Prop where
  leader : Sends s.leader t (n+1) (s.primary n)
  others : ∀ a ∈ s.others, Sends a t (n+1) (pay n a)

variable {s : Lane bus} {a : Provider bus} {d : Provider bus → Nat} {w : Bits Nat}

theorem release (tx : Sends a t (n+1) w) (after : t+8*n+2 ≤ i) :
    pin a.source i ∧ strobe a.source i := by
  obtain ⟨f,p,rfl⟩ := tx.start
  have lo := p.bound; have len := tx.length
  exact Alignment.source.rest p.run p.last (by omega)

theorem openTail (tx : Sends a t (n+1) w) (blank : w n) (after : t+8*n ≤ i+6) :
    pin a.source i := by
  by_cases late : t+8*n+2 ≤ i
  · exact (release tx late).1
  obtain ⟨f,p,rfl⟩ := tx.start
  have lo := p.bound; have cell := p.symbol (tx.data n (by omega))
  by_cases high : i ≤ f+4+8*n
  · exact (cell.body i (by omega) (by omega)).trans blank
  rw [show i = f-3+8*n+8 by omega]; exact cell.edge

theorem Served.data (run : Served s t n) (lt : j < n) (lag : ∀ a, d a ≤ 6) :
    s.level (t+8*j) d = s.allow j := by
  rw [Lane.level,run.leader.shorted.point _ (by omega),Lane.primary,decide_eq_true lt,Bool.and_true]
  unfold Lane.allow; apply congrArg (s.leader.offer j && ·)
  rw [Bool.eq_iff_iff,offerWire,permission,List.all_eq_true,List.all_eq_true]
  exact forall_congr' fun a => forall_congr' fun mem => by rw [(run.others a mem).presents (by omega) _ (lag a),pay,decide_eq_false (by omega),Bool.or_false]

theorem Served.blank (run : Served s t n) : s.level (t+8*n) d = false := by
  rw [Lane.level,run.leader.shorted.point _ (by omega)]; simp [Lane.primary]

theorem Served.clear (run : Served s t n) (after : t+8*n+2 ≤ i) (lag : ∀ a, d a ≤ 6) :
    s.level i d := by
  obtain ⟨x,y⟩ := release run.leader after
  rw [Lane.level,shorted,x,y,offerWire,Bool.and_true,Bool.true_and,List.all_eq_true]
  intro a mem; have small := lag a
  exact openTail (run.others a mem) (by simp [pay]) (by omega)

end Pinwheel.Collective.Transit
