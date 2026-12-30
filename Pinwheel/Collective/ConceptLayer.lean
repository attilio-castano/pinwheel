import Pinwheel.Collective.ConceptColumn

/-! A local composition rule. Interpolate an entire trajectory table
with one closure precisely when no requested output blocks its own inputs. -/
namespace Pinwheel.Collective.Concept

open Classical

variable {X G : Type} {r : Context X G} {s t c : Subset X} {x : X}
    {f : Subset X → Subset X}
variable {I : Type} {p q : I → Subset X}

def Fits (r : Context X G) (p q : I → Subset X) :=
  ∀ i, close r (p i) = q i

def Coherent (p q : I → Subset X) :=
  (∀ i, below (p i) (q i)) ∧
  ∀ i j, below (p i) (q j) → below (q i) (q j)

def outputs (q : I → Subset X) : Context X I := fun x j => ¬q j x

theorem Fits.coherent (ok : Fits r p q) : Coherent p q := by
  constructor
  · intro i; rw [← ok]; exact (law r).grows _
  intro i j le; rw [← ok] at le; rw [← ok i,← ok j]
  have cmp := (law r).mono le; rwa [(law r).stable] at cmp

theorem Coherent.sufficient (h : Coherent p q) : Fits (outputs q) p q := by
  intro i; apply below.symmEq
  · intro x on; apply byContradiction; intro out
    obtain ⟨y,yes,no⟩ := on i out
    exact no (h.1 i _ yes)
  intro x on j no; apply byContradiction; intro cold
  have cmp : below (p i) (q j) := fun y yes => byContradiction fun off => cold ⟨y,yes,off⟩
  exact no (h.2 i j cmp x on)

theorem layer : (∃ (G : Type) (r : Context X G), Fits r p q) ↔ Coherent p q := by
  exact ⟨fun ⟨_,_,fit⟩ => fit.coherent,fun ok => ⟨I,_,ok.sufficient⟩⟩

def Valid (p q : I → Subset X) (c : Subset X) :=
  ∀ i, below (p i) c → below (q i) c

def Covers (r : Context X G) (p q : I → Subset X) :=
  (∀ b, Valid p q (column r b)) ∧
  ∀ i x, ¬q i x → ∃ b, r x b ∧ below (p i) (column r b)

theorem exactCover : Fits r p q ↔ Covers r p q := by
  constructor
  · intro ok; constructor
    · intro b i sub; rw [← ok]
      have cmp := (law r).mono sub; rwa [closed] at cmp
    intro i x no; rw [← ok] at no; exact counterexample no
  intro h i; apply below.symmEq
  · intro x yes; apply byContradiction; intro no
    obtain ⟨b,on,sub⟩ := h.2 i x no
    obtain ⟨y,present,touch⟩ := yes b on
    exact sub y present touch
  intro x live b on; apply byContradiction; intro miss
  have sub : below (p i) (column r b) := fun _ h edge => miss ⟨_,h,edge⟩
  exact h.1 b i sub x live on

end Pinwheel.Collective.Concept
