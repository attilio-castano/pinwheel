import Pinwheel.Collective.HandoffSetup

/-! Only a matching address must survive every prefix. That is enough to maintain reverse renewal. -/
namespace Pinwheel.Collective.Handoff

open Inhibit Banks

variable {κ ι σ : Type} {g : Group ι} {wire : κ → κ} {s : Config κ ι}
  {src : κ → Bool} {k : κ} {i x y : ι} {z : σ} {zs : List σ} {goal : κ → ι}
  {p : Plan κ ι σ} {last : Bool}

def reports (p : Plan κ ι σ) (wire : κ → κ) (g : Group ι) (s : Config κ ι)
    (goal : κ → ι) (zs : List σ) :=
  let x := compute wire g s (p.issue zs)
  ∀ k, x.bits k = zs.map (fun z => p.src k && p.code (goal k) z) ∧
    (p.src k → ∀ i, awake x.finish k i) ∧
    (p.src k = false → ∀ i, awake x.finish k i ↔
      awake s k i ∧ accepts p (goal (wire k)) i zs)

theorem length (p : Plan κ ι σ) (zs : List σ) : (p.issue zs).length = zs.length := by
  induction zs
  · rfl
  · rename_i z zs ih
    simp [Plan.issue,ih]

theorem accept (p : Plan κ ι σ) (x i : ι) (z : σ) (zs : List σ) :
    accepts p x i (z::zs) ↔ passes p x i z ∧ accepts p x i zs := by
  simp [accepts,passes]

theorem Valid.block (h : Valid p wire g s goal) (ne : zs ≠ []) :
    reports p wire g s goal zs := by
  induction zs generalizing s
  · contradiction
  rename_i z zs ih
  intro k
  cases zs
  · simp [Plan.issue,compute,h.emit]
    constructor
    · exact fun side i => (h.source side i z true).mpr (.inl rfl)
    · intro side i
      simp [h.recv side,accepts,passes]
  · rename_i e es
    obtain ⟨msg,old,new⟩ := ih (h.more z) (by simp) k
    rw [Plan.issue,compute,List.map_cons]
    refine ⟨?_,old,?_⟩
    · exact congr (congrArg List.cons (h.emit k z false)) msg
    · intro side i
      refine (new side i).trans ?_
      rw [h.recv side i z false,accept _ _ _ z,and_assoc]

def Distinct (C : Code ι σ) (g : Group ι) (zs : List σ) :=
  ∀ x ∈ g, ∀ y ∈ g, (∀ j ∈ zs, C x j → C y j) → x = y

def flip (src : κ → Bool) := fun k => !src k

/-- On a sending bank only the named address is live. On a receiving
bank every address is live. Only installed addresses are observed. -/
structure Token (src : κ → Bool) (g : Group ι) (s : Config κ ι) (x : κ → ι) : Prop where
  installed : ∀ k, src k → x k ∈ g
  single : ∀ k, src k → ∀ i ∈ g, awake s k i ↔ i = x k
  ready : ∀ k, src k = false → ∀ i ∈ g, awake s k i

theorem Valid.handoff (h : Valid p wire g s goal) (code : Distinct p.code g zs)
    (ne : zs ≠ []) :
    Token (flip p.src) g (compute wire g s (p.issue zs)).finish (goal ∘ wire) := by
  have here (k : κ) (side : flip p.src k) := h.installed (wire k) ((h.sides k).symm ▸ side)
  refine ⟨here,?_,?_⟩
  · intro k side i mem
    have src : p.src k = false := by simpa [flip] using side
    rw [(h.block ne k).2.2 src]
    constructor
    · exact fun a => (code _ (here k side) i mem a.2).symm
    · rintro rfl
      exact ⟨h.ready k src,fun _ _ b => b⟩
  · intro k side i _
    exact (h.block ne k).2.1 (by simpa [flip] using side) i

end Pinwheel.Collective.Handoff
