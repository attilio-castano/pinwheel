import Pinwheel.Collective.TimedFormula

/-! End-to-end statement from the compiled schedule and the
pin contracts to the last observed BUSY fall. -/
namespace Pinwheel.Collective.Timed

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe
open Allocation (copy quietPin together)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {x y z : Line}
variable {v : Fin 3} {lag : Lag}

theorem Formula.execute {word : Line} {F : Formula} {xs : List (Chip bus)}
    (network : Linked word (F.width+1) bus (F.emit 0 0 (F.width+1)) t (fun _ => True) xs) :
    xs.length = F.depth+1 ∧ ∃ last j, xs[F.depth]? = some last ∧ j ≤ F.width+1 ∧
      Alarm last.run (t+5*F.depth) j ∧ (j = F.width+1 ↔ F.truth word) ∧
      ∀ i, Alternate.Edge last.run (t+5*F.depth) i →
        (stamp (t+5*F.depth) i = F.width+1 ↔ F.truth word) := by
  have cert := F.correct word (lo := 0) (base := 0) (hi := F.width+1) (by decide) (by omega)
  obtain ⟨j,run,ans⟩ := cert.works 0 (by decide) (by decide)
  have bound : j ≤ F.width+1 := by rcases ans with ⟨_,eq⟩|⟨_,le⟩ <;> omega
  have id : j = F.width+1 ↔ F.truth word := by
    rcases ans with ⟨yes,eq⟩|⟨no,le⟩
    · exact iff_of_true eq yes
    exact iff_of_false (by omega) no
  have clear : Signal (fun _ => True) t (arrives 0) :=
    fun _ => ⟨fun _ => trivial,fun no => False.elim (no (Nat.zero_le _))⟩
  obtain ⟨size,last,pos,alarm,_⟩ := network.observe clear run bound
  rw [(F.cost _ _ _).1] at size pos alarm
  refine ⟨size,last,j,pos,bound,alarm,id,?_⟩
  intro i edge
  rwa [(alarm.read edge).1]

end Pinwheel.Collective.Timed
