import Pinwheel.Collective.BanksBounds

/-! Forward data and reverse renewal in the same slot. An address can be copied to several receiving banks. -/
namespace Pinwheel.Collective.Handoff

open Inhibit Banks

variable {κ ι σ : Type} {g : Group ι} {wire : κ → κ} {s : Config κ ι}
  {src : κ → Bool} {k : κ} {i x y : ι} {z : σ} {zs : List σ} {goal : κ → ι}

abbrev Code (ι σ : Type) := ι → σ → Bool

structure Plan (κ ι σ : Type) where
  code : Code ι σ
  src : κ → Bool
  gate : κ → σ → Bool
  send : κ → ι → σ → Bool

def Plan.write (p : Plan κ ι σ) (z : σ) (last : Bool) : Wave κ ι :=
  fun k => if p.src k then
    ⟨true,p.gate k z,fun i => p.send k i z,fun _ => false⟩
  else ⟨!last,false,fun _ => false,fun i => !p.code i z⟩

def Plan.issue (p : Plan κ ι σ) : List σ → List (Wave κ ι)
  | [] => []
  | z::zs => p.write z zs.isEmpty :: p.issue zs

def awake (s : Config κ ι) (k : κ) (i : ι) := muted (s k i) = false

def opposite (wire : κ → κ) (src : κ → Bool) :=
  ∀ k, src (wire k) = !src k

/-- Every live sender supplies the same enabled label. The intended
destination in every receiving bank is still live. -/
structure Valid (p : Plan κ ι σ) (wire : κ → κ) (g : Group ι)
    (s : Config κ ι) (goal : κ → ι) : Prop where
  sides : opposite wire p.src
  active : ∀ k, ∃ i ∈ g, awake s k i
  installed : ∀ k, p.src k → goal k ∈ g
  agree : ∀ k, p.src k → ∀ i ∈ g, awake s k i → ∀ z,
    (p.gate k z && p.send k i z) = p.code (goal k) z
  ready : ∀ k, p.src k = false → awake s k (goal (wire k))

def accepts (p : Plan κ ι σ) (x i : ι) (zs : List σ) :=
  ∀ z ∈ zs, p.code x z = true → p.code i z = true

def passes (p : Plan κ ι σ) (x i : ι) (z : σ) :=
  p.code x z = true → p.code i z = true

variable {p : Plan κ ι σ} {last : Bool}

theorem Valid.renew (h : Valid p wire g s goal) (k : κ) (z : σ) (last : Bool) :
    present g (p.write z last k) (s k) = (p.src k || !last) := by
  obtain ⟨i,mem,open_⟩ := h.active k
  unfold awake at open_
  apply Bool.eq_iff_iff.mpr
  cases b : p.src k <;> simp [present,listens,Plan.write,b] <;> grind

theorem Valid.emit (h : Valid p wire g s goal) (k : κ) (z : σ) (last : Bool) :
    yes g (p.write z last k) (s k) = (p.src k && p.code (goal k) z) := by
  obtain ⟨i,mem,open_⟩ := h.active k
  cases b : p.src k
  · simp [yes,Plan.write,b,speaks]
  · have msg := h.agree k b
    unfold awake at msg open_
    apply Bool.eq_iff_iff.mpr
    simp [yes,Plan.write,b,speaks,listens]
    grind

theorem Valid.source (h : Valid p wire g s goal) (side : p.src k)
    (i : ι) (z : σ) (last : Bool) :
    awake (advance wire g (p.write z last) s) k i ↔ (last ∨ awake s k i) := by
  unfold awake advance
  rw [tail_pins,h.renew,h.emit,h.sides k,side]
  cases last <;> simp

theorem Valid.recv (h : Valid p wire g s goal) (side : p.src k = false)
    (i : ι) (z : σ) (last : Bool) :
    awake (advance wire g (p.write z last) s) k i ↔
      awake s k i ∧ passes p (goal (wire k)) i z := by
  unfold awake advance
  rw [tail_pins,h.renew,h.emit,h.sides k,side]
  simp [Plan.write,side,passes]

theorem Valid.more (h : Valid p wire g s goal) (z : σ) :
    Valid p wire g (advance wire g (p.write z false) s) goal := by
  have keep (k : κ) (side : p.src k = false) :=
    (h.recv side (goal (wire k)) z false).mpr ⟨h.ready k side,fun v => v⟩
  refine ⟨h.sides,?_,h.installed,?_,keep⟩
  · intro k
    cases side : p.src k
    · exact ⟨_,h.installed (wire k) (by rw [h.sides k,side]; rfl),keep k side⟩
    · obtain ⟨i,mem,live⟩ := h.active k
      exact ⟨i,mem,(h.source side i z false).mpr (.inr live)⟩
  · intro k side i mem live
    exact h.agree k side i mem (by simpa [h.source side] using live)

end Pinwheel.Collective.Handoff
