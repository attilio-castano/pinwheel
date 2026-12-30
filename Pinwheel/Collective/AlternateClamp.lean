import Pinwheel.Collective.AlternatePeriodic

/-! The boundary is already driven by the low mask. A two-low,
one-high duration therefore gives a single release at offset
three, repeated every four clocks. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe

variable {bus t n j i f k d : Nat} {c : Cell} {p : Program} {h : Execution bus p}

open Feedback.Drain (Fell)

def clamp : Cell := {lowDuration := 1, lowPins := {enabled := 7}}

def Clamp (h : Execution bus p) (t n : Nat) := Timed h clamp t n

def Period (h : Execution bus p) (t : Nat) :=
  ∀ d, 0 < d → d ≤ 4 → (h.state (t+d)).pins = if d = 3 then {} else clamp.lowPins

theorem Clamp.wave (go : Clamp h t n) :
    (∀ i, i < t → (h.state i).pins = {}) ∧ (h.state t).pins = clamp.lowPins ∧
    (∀ j, j ≤ n → Period h (t+4*j)) ∧ Fell h (t+4*(n+1)) := by
  have code : Pattern clamp 4 (fun d => if d = 3 then {} else clamp.lowPins) := by
    exact ⟨rfl,rfl,rfl,by decide,by decide +kernel⟩
  exact Timed.wave go code

theorem Clamp.before (go : Clamp h t n) (lt : i < t) (v : Fin 3) : high h i v := by
  rw [high,go.wave.1 i lt]
  simp

theorem Clamp.shut (go : Clamp h t n) (lo : t ≤ i) (hi : i < t+3) (v : Fin 3) :
    ¬high h i v := by
  have eq : (h.state i).pins = clamp.lowPins := by
    rcases Nat.eq_or_lt_of_le lo with eq|gt
    · exact eq ▸ go.wave.2.1
    have atD := go.wave.2.2.1 0 (Nat.zero_le n) (i-t) (by omega) (by omega)
    rwa [if_neg (by omega),show t+4*0+(i-t) = i by omega] at atD
  rw [high,eq]
  have : ∀ v : Fin 3, clamp.lowPins.enabled[v.val]'v.isLt ≠ false := by decide +kernel
  exact this v

theorem Clamp.pass (go : Clamp h t n) (le : j ≤ n) (v : Fin 3) :
    high h (t+3+4*j) v := by
  have atD := go.wave.2.2.1 j le 3 (by decide) (by decide)
  rw [high,show t+3+4*j = t+4*j+3 by omega,atD,if_pos rfl]
  simp

end Pinwheel.Collective.Alternate
