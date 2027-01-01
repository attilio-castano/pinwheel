import Pinwheel.Collective.FlowAmbient

/-! An author supplies commands for named roles and an undistinguished rest.
For the latter test the four possible sets of initial membership bits. -/
namespace Pinwheel.Collective.Flow.Four

open Duplex Screen Copy

def rename (f : α → ι) : Cmd ι → Cmd α
  | .question a => .question (a ∘ f)
  | .protect a => .protect (a ∘ f)
  | .wake => .wake
  | .retire => .retire

def panels : List (Bool → Bool) := [nobody,id,not,everybody]

def passes (g : List ι) (w : List (Cmd (Option ι))) (x y : Mask ι) :=
  panels.all fun extra =>
    let h := panel g extra
    let z := finish h (enroll (sample x)) ((tape w).map (action forgetBit))
    h.all fun i => z i == enroll (sample y) i

variable {α ι : Type} {g : List ι} {q : List α} {w : List (Cmd (Option ι))}
  {f : α → Option ι} {z t : Mask ι} {x y : Mask α}

theorem renamed {m : α → ι} {v : List (Cmd ι)} :
    tape (v.map (rename m)) = (tape v).map (action m) := by
  simp only [tape,List.map_map]
  apply List.map_congr_left
  intro a _
  cases a <;> rfl

theorem valid_tape {v : List (Cmd ι)} : Valid (tape v) := by
  exact Core.valid

theorem all_panels : Covers panels := by
  intro r
  have e (f : Bool → Bool) : r = f ↔ (r true = f true ∧ r false = f false) := by
    rw [funext_iff]
    exact ⟨fun k => ⟨k true,k false⟩, by rintro ⟨p,q⟩ b; cases b <;> assumption⟩
  simp only [panels,List.mem_cons,List.not_mem_nil,e]
  cases r false <;> cases r true <;> decide +kernel

theorem verified (p : passes g w z t = true) : localCheck g (tape w) z t := by
  intro extra
  have h := List.all_eq_true.mp p extra (all_panels extra)
  rw [←renamed] at h ⊢
  refine ⟨_,ordered_macro valid_tape,?_⟩
  exact fun i a => beq_iff_eq.mp (List.all_eq_true.mp h i a)

theorem populations (a : Covers g) (b : Covers q) (c : Copy.covers q f)
    (p : agrees f x z) (r : agrees f y t) (h : ∀ j, f j = none → y j = x j)
    (k : passes g w z t = true) : Moves q (enroll x) (tape (w.map (rename f))) (enroll y) := by
  rw [renamed]
  exact Copy.lift a b c p r h (verified k)

end Pinwheel.Collective.Flow.Four
