import Pinwheel.Collective.FlowSpareWord
import Pinwheel.Collective.FlowFlipGap

/-! Retain a direct data bit at every ordinary site. Recycle just one
extra absent site. The exponential separation is sensitive to one bit. -/
namespace Pinwheel.Collective.Flow.Spare

open Duplex Screen Copy Four

variable {n : Nat} {j i : Fin n}

def spare (x : Colors.SetOf n) : Colors.SetOf (n+1) := Fin.cases false x

def assisted (j i : Fin n) (w : List (Cmd (Option Role))) :=
  gate j.succ i.succ 0 w

theorem target (z : Colors.SetOf n) :
    controlled j.succ i.succ (spare z) = spare (controlled j i z) := by
  funext k
  cases k using Fin.cases
  · simp [controlled,spare,solo,Ne.symm (Fin.succ_ne_zero i)]
  simp [controlled,spare,solo]
  apply Bool.eq_iff_iff.mpr
  simp

theorem reuse {w : List (Cmd (Option Role))} (p : test w = true) (e : j ≠ i) (z : Colors.SetOf n) :
    Moves (List.finRange (n+1)) (enroll (spare z)) (tape (assisted j i w))
      (enroll (spare (controlled j i z))) := by
  have d : Distinct j.succ i.succ 0 := ⟨by simpa using e,Ne.symm (Fin.succ_ne_zero _),Ne.symm (Fin.succ_ne_zero _)⟩
  rw [←target]
  exact all_sizes List.mem_finRange d (by simp [spare]) p

theorem size {w : List (Cmd (Option Role))} : (tape (assisted j i w)).length = w.length := by
  simp [cost,assisted,gate]

end Pinwheel.Collective.Flow.Spare
