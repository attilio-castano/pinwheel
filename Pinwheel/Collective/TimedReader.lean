import Pinwheel.Collective.TimedWinner

/-! The last guard alone gives the score, with no ambiguous cases
even when every priority rule fails. -/
namespace Pinwheel.Collective.Timed

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe
open Allocation (copy quietPin together)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {x y z : Line}
variable {v : Fin 3} {lag : Lag}

theorem Menu.execute {word : Line} {menu : Menu} {xs : List (Chip bus)}
    (network : Linked word (menu.top 0) bus (menu.emit 0) t (fun _ => True) xs) :
    xs.length = menu.guards ∧ ∃ last j,
      xs[menu.guards-1]? = some last ∧ j ≤ menu.top 0 ∧
      Alarm last.run (t+5*(menu.guards-1)) j ∧ j-menu.internal = menu.score word ∧
      ∀ i, Alternate.Edge last.run (t+5*(menu.guards-1)) i →
        stamp (t+5*(menu.guards-1)) i - menu.internal = menu.score word := by
  obtain ⟨j,run,fit,eq⟩ := (menu.correct word 0).2 0 (Nat.le_refl _)
  rw [Nat.zero_add] at eq
  have clear : Signal (fun _ => True) t (arrives 0) :=
    fun _ => ⟨fun _ => trivial,fun no => False.elim (no (Nat.zero_le _))⟩
  obtain ⟨size,last,pos,alarm,_⟩ := network.observe clear run fit
  have cost := (menu.cost 0).1
  have len : (menu.emit 0).depth = menu.guards-1 := by omega
  rw [len] at pos alarm
  refine ⟨size.trans cost,last,j,pos,fit,alarm,eq,?_⟩
  intro i edge
  rwa [(alarm.read edge).1]

end Pinwheel.Collective.Timed
