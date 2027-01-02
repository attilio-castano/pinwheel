import Pinwheel.Collective.CadencePulse
import Pinwheel.Collective.CadenceTogether

/-! A single extra word buys every timing residue through the largest four-tick stream stride. -/
namespace Pinwheel.Collective.Cadence

open Program.StreamingReady Pipeline Cycle

variable {d n i m j Q q t s u : Nat} {low high : Fin 256}

/-- At h credits past a threshold the end marker adds exactly Q ticks.
    All four timer arguments are encoded field values. -/
structure Tune (d Q h : Nat) (low high l r : Fin 256) : Prop where
  rate : (hear low high).stride = 4*d
  origin : 4*d*h + (l.val+r.val+4) = Q+low.val

theorem delayFields (pos : 0 < d) (large : d ≤ 128)
    (offset : 4 ≤ q) (top : q ≤ 4*d+3) :
    ∃ low high l r : Fin 256, (hear low high).stride = 4*d ∧
      l.val+r.val+4+(2*d-2) = q+low.val := by
  by_cases endCase : q=515
  · have force : d=128 := by omega
    subst d q
    exact ⟨253,255,255,255,by decide⟩
  obtain ⟨l,r,eq⟩ := pulseExists offset (by omega)
  let x : Fin 256 := ⟨2*d-2,by omega⟩
  refine ⟨x,x,l,r,?_,?_⟩
  · simp only [hear,Profile.stride,x]
    omega
  rw [eq]

theorem tune (pos : 0 < d) (large : d ≤ 128) (enough : 4*d*(i+1)+4 ≤ Q) :
    ∃ h, i < h ∧ 4*d*h ≤ Q+254 ∧ ∃ low high l r : Fin 256, Tune d Q h low high l r := by
  let u := Q+(2*d-2)-4
  have stride : 0 < 4*d := by omega
  have eq := Nat.div_add_mod u (4*d)
  have lim := Nat.mod_lt u stride
  obtain ⟨low,high,l,r,rate,off⟩ := delayFields pos large (Nat.le_add_left 4 (u%(4*d))) (by omega)
  refine ⟨u/(4*d),?_,?_,low,high,l,r,rate,?_⟩
  · change i+1 ≤ u/(4*d)
    apply (Nat.le_div_iff_mul_le stride).mpr
    rw [Nat.mul_comm]
    unfold u
    omega
  · have : u ≤ Q+254 := by unfold u; omega
    omega
  have : u+4 = Q+(2*d-2) := by unfold u; omega
  omega

end Pinwheel.Collective.Cadence
