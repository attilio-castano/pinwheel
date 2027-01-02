import Pinwheel.Collective.MirrorTimer

/-! A reverse date blocks a half-open interval. The reply waits
for both its input and an unblocked aperture. -/
namespace Pinwheel.Collective.Mirror

open Classical Program.StreamingReady Pipeline Skew Ordinal Allocation
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Allocation.Stream}
variable {v : Fin 3} {lag : Lag} {x y : Line}

variable {a₁ : Program} {reply : Execution bus a₁} {incoming : Line}

def limit (n w j : Nat) := j < w ∨ n+1 ≤ j

theorem vetoWindow (link : Attached veto h (together x y) t (2*n+2) n)
    (date : levelAfter x t e) (bar : Level y t (limit n w))
    (bound : w ≤ n) (fit : e ≤ w) :
    Alarm h t (2*n+1-(w-e)) ∧ ∀ v lag, Carries (quietPin h v lag) (t+6) (n+1)
      (fun j => ¬ Allocation.take n (block n e w) j) := by
  have test := ((link.positive rfl).run
    (((date : Level x t _).carries _).and (bar.carries _)))
  have stop : Found (block n e w) (2*n+2) (n+1) (2*n+1-(w-e)) :=
    ⟨by omega,drain bound fit⟩
  refine ⟨test.time stop,?_⟩
  intro v lag j lt
  exact (test.vetoing stop).next v lag j (by omega)

theorem waitFree
    (link : Attached copy reply (together incoming (quietPin h v lag)) (t+6) (n+1) 0)
    (line : Carries (quietPin h v lag) (t+6) (n+1)
      (fun j => ¬ Allocation.take n (block n e w) j))
    (arrive : levelAfter incoming (t+6) s)
    (bound : w ≤ n) (fit : e ≤ w) (slot : s ≤ n) :
    Alarm reply (t+6) (Hall.hold e w s) ∧ ∀ pin delay,
      levelAfter (quietPin reply pin delay) (t+6+12) (Hall.hold e w s) := by
  have wire : Carries (together incoming (quietPin h v lag)) (t+6) (n+1) (free n e w s) :=
    ((arrive : Level incoming (t+6) _).carries _).and line
  have stop : Found (free n e w s) (n+1) (0+1) (Hall.hold e w s) :=
    ⟨by unfold Hall.hold; split <;> omega,depart bound fit slot⟩
  have go := link.positive rfl
  exact ⟨(go.run wire).time stop,fun v lag => (outputLevel go wire stop copy_open v lag).next⟩

end Pinwheel.Collective.Mirror
