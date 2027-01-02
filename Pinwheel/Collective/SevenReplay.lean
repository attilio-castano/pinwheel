import Pinwheel.Collective.SevenCheck
import Pinwheel.Collective.SevenRepeat

/-! The START counts can change on the same eight installations.
Only the drive of the faulty slot is replaced. Its internal state
is simulated for bookkeeping and cannot affect a wire. -/
namespace Pinwheel.Collective.Seven.Forward

open Program.StreamingReady
open Machine (Circuit Free stamp)

abbrev Seat := Option Participant

def device (f : Plan) (q : Trial) : Seat → Part
  | some i => pins f q i
  | none => .listener

def circuit (f : Plan) (q : Trial) (other : Nat → Bool) : Circuit Seat where
  program := fun i => (device f q i).image
  count := fun i => (device f q i).count
  wire := fun t v _ => lineAt q.fault (action q other t) (fun i => (v (some i)).enabled[0])

variable {t : Nat} {s : Seat → State 1}

theorem unchanged (f q u v w) : (circuit f q u).program = (circuit f v w).program := by
  funext i
  cases i
  · rfl
  rename_i i
  change (Part.voter (f i) (q.vote i)).image = (Part.voter (f i) (v.vote i)).image
  cases f i <;> rfl

theorem independent (p : Part) : Machine.Independent p.image := by
  intro x y
  cases p
  · rename_i r b
    cases r <;> rfl
  rfl

theorem compatible (f q other s) : (circuit f q other).Compatible (a := 1) s := by
  exact fun i => independent (device f q i) _ _

theorem bridge (f q other t) : (circuit f q other).run (Circuit.cold 1) t =
    fun i => (device f q i).run (run f q other t) := by
  induction t
  · rfl
  rename_i t ih
  rw [Circuit.run,ih,run]
  funext i
  simp only [Part.run,Machine.actual]
  cases t <;> rfl

theorem replay (f q other) (ok : ∀ i, Free (s i)) (on : 3 ≤ t) (i) :
    (circuit f q other).run s t i =
      stamp ((device f q i).run (run f q other t)) (s i).generation ((s i).transfer+1) := by
  have eq := ((circuit f q other).restart ok).mp (compatible f q other s) t on i
  rw [bridge] at eq
  exact eq

theorem sample (f q other) (ok : ∀ i, Free (s i)) (on : 3 ≤ t) (i) :
    (circuit f q other).raw s t i =
      lineAt q.fault (action q other t) (drive f q (run f q other t)) := by
  rw [Circuit.wiring _ (((circuit f q other).restart ok).mp (compatible f q other s) t on)]
  rw [Circuit.raw,bridge]
  rfl

theorem pair_read (f q other) (ok : ∀ i, Free (s i)) (i) :
    let read := fun t => (circuit f q other).raw s t i
    (read 9, read 20) = window f q := by
  dsimp only
  rw [sample f q other ok (by decide),sample f q other ok (by decide)]
  exact contacts ..

theorem recordsAgain (f q other) (ok : ∀ i, Free (s i)) (late : 36 ≤ t) (i) :
    ((circuit f q other).run s t i).phase =
      status ((device f q i).answer (first q) (second f q)) := by
  rw [replay _ _ _ ok (by omega)]
  exact deadline f q other late _

end Pinwheel.Collective.Seven.Forward
