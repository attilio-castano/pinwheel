import Pinwheel.Collective.TimedGate

/-! Nonempty chains of passive groups. Stages pass only a
date. Each host can recover the output at its own stage. -/
namespace Pinwheel.Collective.Timed

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe
open Allocation (copy quietPin together)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {x y z : Line}
variable {v : Fin 3} {lag : Lag}
variable {word : Line}
variable {g g₁ g₂ : Group} {b : Veto}

inductive Plan
  | one (net : Group)
  | next (net : Group) (rest : Plan)

def Plan.depth : Plan → Nat
  | .one _ => 0
  | .next _ rest => rest.depth+1

def Plan.sends : Plan → List Veto
  | .one g => g
  | .next g rest => g ++ rest.sends

inductive Runs (word : Line) : Plan → Nat → Nat → Prop
  | one {g : Group} {s j : Nat} : Pass word g s j → Runs word (.one g) s j
  | next {g : Group} {rest : Plan} {s u j : Nat} :
      Pass word g s u → Runs word rest u j → Runs word (.next g rest) s j

inductive Linked (word : Line) (k : Nat) (bus : Nat) :
    Plan → Nat → Line → List (Chip bus) → Prop
  | one {g : Group} {t : Nat} {x y : Line} {a : Chip bus} :
      Net word t g y → Listen a.run (together x y) t k →
      Linked word k bus (.one g) t x [a]
  | next {g : Group} {t : Nat} {x y : Line} {a : Chip bus} {rest : Plan}
      {xs : List (Chip bus)} {lag : Lag} :
      Net word t g y → Listen a.run (together x y) t k →
      Linked word k bus rest (t+5) (quietPin a.run 0 lag) xs →
      Linked word k bus (.next g rest) t x (a::xs)

variable {a b₁ : Plan} {xs : List (Chip bus)}

theorem Runs.up (run : Runs word a s j) : s ≤ j := by
  induction run
  · exact Pass.up (by assumption)
  rename_i hit _ ih
  exact Nat.le_trans hit.up ih

theorem Runs.mono (left : Runs word a s j) (right : Runs word a u i) (le : s ≤ u) :
    j ≤ i := by
  induction left generalizing u i
  · rename_i pass
    cases right
    exact pass.mono (by assumption) le
  rename_i pass _ ih
  cases right
  exact ih (by assumption) (pass.mono (by assumption) le)

theorem Runs.unique (left : Runs word a s j) (right : Runs word a s i) : j = i := by
  exact Nat.le_antisymm (left.mono right (Nat.le_refl _)) (right.mono left (Nat.le_refl _))

theorem Linked.observe (board : Linked word k bus a t x xs)
    (data : Signal x t (arrives s)) (run : Runs word a s j) (fit : j ≤ k) :
    xs.length = a.depth+1 ∧ ∃ last, xs[a.depth]? = some last ∧
      Alarm last.run (t+5*a.depth) j ∧
      ∀ v lag, Signal (quietPin last.run v lag) (t+5*(a.depth+1)) (arrives j) := by
  induction board generalizing s
  · rename_i g t x y chip drive listen
    cases run
    rename_i pass
    have result := operate listen data drive pass fit
    exact ⟨rfl,chip,rfl,result⟩
  rename_i g t x y chip rest xs lag drive listen _ ih
  cases run
  rename_i u pass run
  have result := operate listen data drive pass (Nat.le_trans run.up fit)
  obtain ⟨len,last,whereAt,alarm,out⟩ := ih (result.2 0 lag) run
  refine ⟨by rw [List.length_cons,len,Plan.depth],last,?_,?_,?_⟩
  · simpa [Plan.depth]
  · rw [Plan.depth,show t+5*(rest.depth+1) = t+5+5*rest.depth by omega]
    exact alarm
  rw [Plan.depth,show t+5*(rest.depth+1+1) = t+5+5*(rest.depth+1) by omega]
  exact out

end Pinwheel.Collective.Timed
