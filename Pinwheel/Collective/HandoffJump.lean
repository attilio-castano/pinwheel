import Pinwheel.Collective.HandoffBlock

/-! Use a public query at cold load. All subsequent gates depend only on private rows. -/
namespace Pinwheel.Collective.Handoff

open Inhibit Banks

variable {κ ι σ : Type} {g : Group ι} {wire : κ → κ} {s : Config κ ι}
  {src : κ → Bool} {k : κ} {i x y : ι} {z : σ} {zs : List σ} {goal : κ → ι}
  {p : Plan κ ι σ} {last : Bool}
  {C : Code ι σ} {addr : κ → ι} {f : κ → ι → ι}

def init (C : Code ι σ) (src : κ → Bool) (addr : κ → ι) : Plan κ ι σ :=
  ⟨C,src,fun k => C (addr k),fun _ _ _ => true⟩

def jump (C : Code ι σ) (src : κ → Bool) (f : κ → ι → ι) : Plan κ ι σ :=
  ⟨C,src,fun _ _ => true,fun k i => C (f k i)⟩

def legal (g : Group ι) (f : κ → ι → ι) := ∀ k, ∀ i ∈ g, f k i ∈ g

def toRow (f : κ → ι → ι) (addr : κ → ι) (k : κ) := f k (addr k)

theorem alternate (sides : opposite wire src) : opposite wire (flip src) := by
  intro k
  simp [flip,sides k]

theorem boot (sides : opposite wire src) (hx : ∀ k, addr k ∈ g) (C : Code ι σ) :
    Valid (init C src addr) wire g allLive addr := by
  refine ⟨sides,fun k => ⟨addr k,hx k,rfl⟩,fun k _ => hx k,?_,fun _ _ => rfl⟩
  intro k _ i _ _ z
  simp [init]

theorem Token.step (h : Token src g s addr) (sides : opposite wire src)
    (closed : legal g f) (C : Code ι σ) :
    Valid (jump C src f) wire g s (toRow f addr) := by
  refine ⟨sides,?_,?_,?_,?_⟩
  · intro k
    cases side : src k
    · have mem := h.installed (wire k) (by rw [sides k,side]; rfl)
      exact ⟨_,mem,h.ready k side _ mem⟩
    · have mem := h.installed k side
      exact ⟨_,mem,(h.single k side _ mem).mpr rfl⟩
  · exact fun k side => closed k _ (h.installed k side)
  · intro k side i mem live z
    have here := (h.single k side i mem).mp live
    simp [jump,here,toRow]
  · intro k side
    have mem := h.installed (wire k) (by rw [sides k]; exact congrArg (!·) side)
    exact h.ready k side _ (closed _ _ mem)

end Pinwheel.Collective.Handoff
