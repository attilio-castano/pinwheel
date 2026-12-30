import Pinwheel.Collective.AlternateData

/-! Resolve each wire over the participating owners. -/
namespace Pinwheel.Collective.Alternate

open Classical Pooling Strobe
open Feedback.Drain (Fell)

variable {bus n k m j i t d : Nat} {U : Type}
variable {sheets : U → Sheet n k m} {lanes : U → Fin k → Fin m → Source bus}
variable {b : Fin k} {a zero : Fin m}

def population (sheets : U → Sheet n k m) (s : Sheet n k m) := ∃ u, sheets u = s

def signal (lanes : U → Fin k → Fin m → Source bus) (b : Fin k) (a : Fin m) (i : Nat) :=
  ∀ u, released (lanes u b a) 0 i

def Codes (sheets : U → Sheet n k m) (lanes : U → Fin k → Fin m → Source bus)
    (zero : Fin m) (t : Nat) :=
  ∀ u b a, Coded (lanes u b a) (sheets u) b a zero t

theorem owners (F : Sheet n k m → Prop) :
    (∀ s, population sheets s → F s) ↔ ∀ u, F (sheets u) := by
  simp [population]

theorem Codes.rest (go : Codes sheets lanes zero t) (gt : t+8*n+8 < i) :
    signal lanes b a i := by
  exact fun u => (go u b a).after gt

theorem Codes.early [Nonempty U] (go : Codes sheets lanes zero t)
    (le : j ≤ n) (small : d < 2) :
    signal lanes b a (t+2+8*j+d) ↔
      (outward (fun _ _ => zero) (population sheets)).gate j (b,some a) := by
  simp only [signal,fun u => (go u b a).early le small,outward,Options.send.early,
    Options.mergeAll.allow,owners,okAt]
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact iff_of_false (fun h => Nat.lt_irrefl _ (h (Classical.choice ‹Nonempty U›)).choose)
      (fun h => Nat.lt_irrefl _ h.choose)
  exact ⟨fun h => ⟨lt,fun u => (h u).choose_spec⟩,fun h u => ⟨lt,h.choose_spec u⟩⟩

theorem Codes.late (go : Codes sheets lanes zero t)
    (lt : j < n) (small : d < 2) :
    signal lanes b zero (t+6+8*j+d) ↔
      (inward (fun _ _ => zero) (population sheets)).gate j b := by
  have code (u : U) : Double (lanes u b zero) (sheets u) b zero t := by
    simpa [Coded] using go u b zero
  simp only [signal,fun u => (code u).late (Nat.le_of_lt lt) small,inward,Options.send.late,
    Options.mergeAll.need,owners,askAt]
  exact ⟨fun h => ⟨lt,fun u => (h u).choose_spec⟩,fun h u => ⟨lt,h.choose_spec u⟩⟩

end Pinwheel.Collective.Alternate
