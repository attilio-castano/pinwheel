import Pinwheel.Collective.AddressBand

/-! A line only has to be correct on its address slots. A single
periodic stream tests a moving interval of residues, including parity. -/
namespace Pinwheel.Collective.Address

open Classical Program.StreamingReady Pipeline Skew Team
open Strobe hiding hits
open Options (hits)
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}

variable {low high : Fin 256}

def window (period cut offset : Nat) : Line :=
  fun j => cut ≤ (j+offset)%period

theorem turn (go : Alternate.Timed h (trainCell low high) f n)
    (span : low.val+high.val+3 = stride u*m) (dark : low.val+2 = stride u*a)
    (size : 3 ≤ u.val) (lt : r < m) (fit : k ≤ n)
    (lo : f + stride u*m*k + stride u*r + 1 ≤ lag.tick i)
    (hi : lag.tick i ≤ f + stride u*m*k + stride u*r + 4) (v : Fin 3) :
    quietPin h v lag i ↔ a ≤ r := by
  have wide : 7 ≤ stride u := by unfold stride; omega
  have bound := gap u 0 lt
  unfold after at bound
  have endAt : lag.tick i < f + stride u*m*k + stride u*m := by omega
  have w := wave go span fit (i := lag.tick i) (by omega) (by omega)
  have on : ∀ a : Fin 3, Mirror.shade.enabled[a.val]'a.isLt = true := by decide +kernel
  rw [quietPin,Lag.sees,output,w]
  by_cases le : a ≤ r
  · have := Nat.mul_le_mul_left (stride u) le
    rw [if_pos ⟨by omega,endAt⟩]
    simp [le]
  have gap' := gap u 0 (Nat.lt_of_not_ge le)
  unfold after at gap'
  rw [if_neg (by omega)]
  simp [le,on]

theorem periodic (go : Alternate.Timed h (trainCell low high) f k)
    (span : low.val+high.val+3 = stride u*m) (dark : low.val+2 = stride u*a)
    (size : 3 ≤ u.val) (align : f+stride u*d = e+3)
    (length : (n+d)/m ≤ k) (v : Fin 3) (lag : Lag) :
    Table (quietPin h v lag) u e n (window m a d) := by
  intro j fit i lo hi
  have pos : 0 < m := Nat.pos_of_ne_zero fun z => by simp [z] at span
  have cycles : (j+d)/m ≤ k :=
    Nat.le_trans (Nat.div_le_div_right (Nat.add_le_add_right fit d)) length
  have eq : f+stride u*m*((j+d)/m)+stride u*((j+d)%m) = after u e j+3 := by
    rw [Nat.add_assoc,Nat.mul_assoc,← Nat.mul_add,Nat.add_comm (m*((j+d)/m)),
      Nat.mod_add_div, Nat.mul_add, after]
    omega
  have := lag.prior i
  have := lag.now i
  exact turn go span dark size (Nat.mod_lt _ pos) cycles (by omega) (by omega) v

theorem parity (go : Alternate.Timed h (trainCell low high) (e+3) (n/2))
    (dark : low.val+2 = stride u) (light : high.val+1 = stride u)
    (size : 3 ≤ u.val) (v : Fin 3) (lag : Lag) :
    Table (quietPin h v lag) u e n (fun j => j%2 = 1) := by
  intro j fit i lo hi
  have see := periodic go (m := 2) (a := 1)
    (by omega) (by omega) size (d := 0) (by simp) (Nat.le_refl _) v lag j fit i lo hi
  rw [see,window]
  omega

theorem residue (fit : b < m) (j : Nat) :
    window m (m-1) (m-1-b) j ↔ j%m = b := by
  have lt : j%m < m := Nat.mod_lt _ (by omega)
  rw [window,Nat.add_mod,Nat.mod_eq_of_lt (show m-1-b < m by omega)]
  by_cases less : j%m+(m-1-b) < m
  · rw [Nat.mod_eq_of_lt less]; omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem batch (go : Alternate.Timed h (trainCell low high) f k)
    (dark : low.val+2 = stride u*(m-1)) (light : high.val+1 = stride u)
    (size : 3 ≤ u.val) (fit : b < m) (align : f+stride u*(m-1-b) = e+3)
    (length : (n+(m-1-b))/m ≤ k) (v : Fin 3) (lag : Lag) :
    Table (quietPin h v lag) u e n (fun j => j%m = b) := by
  have span : low.val+high.val+3 = stride u*m := by
    have h := Nat.mul_succ (stride u) (m-1)
    rw [show (m-1).succ = m by omega] at h
    omega
  intro j le i lo hi
  exact (periodic go span dark size align length v lag j le i lo hi).trans (residue fit j)

end Pinwheel.Collective.Address
