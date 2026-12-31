import Pinwheel.Collective.DeadlinePeak
import Pinwheel.Collective.SpectrumStop
import Pinwheel.Collective.CadenceTimer

/-! Each deadline clock computes a cumulative count with a private, preprogrammed timing origin. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}
open Program.StreamingReady Pipeline Cycle Cadence SampleLine
open Strobe (Chip)
variable {I : Type} {a f δ : Nat} {p : Program} {h : Execution a p}
  {party : I → Chip a} {lags : I → Nat} {locals : I → List Bool}
  {low high : Fin 256}

def Input (A m : Nat) (gs : List Nat) :=
  m+1 ≤ A ∧ gs ≠ [] ∧ ∀ d ∈ gs, A < d ∧ d ≤ A+m+1

def width (A m : Nat) := 2*(A+m)+1

def epoch (t A m n Q : Nat) := t+4*(width A m*n)+Q

def Stamp (A : Nat) (b : Nat → Nat) (gs : List Nat) (base i y : Nat) :=
  y+4*(A+i)*i = base + b i + 4*(A+i)*ready (A+i) gs

theorem Input.sentinel (h : Input A m gs) : ready A gs = 0 := by
  apply List.countP_eq_zero.mpr
  intro d hd
  simp
  exact (h.2.2 d hd).1

theorem Input.wide (h : Input A m gs) (bound : i ≤ m) :
    Spectrum.Wide (width A m) (A+i) gs := by
  intro d hd
  have := h.2.2 d hd
  unfold width
  omega

theorem charge (lo : 0 < g) (hi : g ≤ 2*d) :
    Spectrum.fee d g + (if g ≤ d then 1 else 0) = 2 := by
  by_cases le : g ≤ d
  · rw [if_pos le,show Spectrum.fee d g = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]
  rw [if_neg le,show Spectrum.fee d g = 2 from Nat.div_eq_of_lt_le (by omega) (by omega)]

theorem Input.bill (h : Input A m gs) (i : Nat) :
    Spectrum.bill (A+i) gs + ready (A+i) gs = 2*gs.length := by
  obtain ⟨a,nonempty,range⟩ := h
  clear nonempty
  induction gs
  · rfl
  rename_i x gs ih
  have := ih (fun d hd => range d (by simp [hd]))
  have head := range x (by simp)
  have pay := charge (d := A+i) (show 0<x by omega) (by omega)
  unfold Spectrum.bill ready at *
  rw [List.map_cons,List.sum_cons,List.countP_cons,List.length_cons]
  simp only [decide_eq_true_eq]
  omega

end Pinwheel.Collective.Deadline
