import Pinwheel.Collective.ConceptLayer

/-! Check a proposed schedule one adjacent pair of tables at a time.
Column identities stay available even if the selected entries vary. -/
namespace Pinwheel.Collective.Concept

variable {X G I : Type}

def run (r : Nat → Context X G) (s : Subset X) : Nat → Subset X
  | 0 => s
  | k+1 => close (r k) (run r s k)

def Realizes (r : Nat → Context X G) (u : Nat → I → Subset X) (h : Nat) :=
  ∀ j, j ≤ h → ∀ i, run r (u 0 i) j = u j i

variable {u : Nat → I → Subset X} {h j : Nat} {r : Nat → Context X G}

theorem chain : Realizes r u h ↔ ∀ j, j < h → Fits (r j) (u j) (u (j+1)) := by
  constructor
  · intro ok j lt i; rw [← ok j (by omega) i,← ok (j+1) lt i,run]
  intro good j le i; induction j
  · rfl
  rename_i j ih; rw [run,ih (by omega),good j le i]

theorem program : Realizes r u h ↔ ∀ j, j < h → Covers (r j) (u j) (u (j+1)) := by
  simp [chain,exactCover]

theorem achievable : (∃ (G : Type) (r : Nat → Context X G), Realizes r u h) ↔
    ∀ j, j < h → Coherent (u j) (u (j+1)) := by
  constructor
  · rintro ⟨_,_,ok⟩ j lt; exact (chain.mp ok j lt).coherent
  intro ok; exact ⟨I,fun j => outputs (u (j+1)),chain.mpr fun j lt => (ok j lt).sufficient⟩

variable {s t : Subset X}

theorem run.progress (r : Nat → Context X G) (s : Subset X) (le : j ≤ h) :
    below (run r s j) (run r s h) := by
  induction le
  · exact below.rfl _
  rename_i i _ ih; exact ih.trans ((law (r i)).grows _)

theorem run.keep (r : Nat → Context X G) (s : Subset X) (j : Nat) : below s (run r s j) := by
  exact run.progress r s (Nat.zero_le j)

theorem run.mono (r : Nat → Context X G) (j : Nat) (le : below s t) :
    below (run r s j) (run r t j) := by
  induction j
  · exact le
  rename_i i ih; exact (law (r i)).mono ih

theorem run.force (r : Nat → Context X G) (s : Subset X) (lt : j < h) :
    below (close (r j) s) (run r s h) := by
  exact ((law (r j)).mono (keep r s j)).trans (progress r s lt)

end Pinwheel.Collective.Concept
