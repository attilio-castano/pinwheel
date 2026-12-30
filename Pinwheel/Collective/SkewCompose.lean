import Pinwheel.Collective.SkewOffers

/-! Refine a schedule by an independent permission. The shared gate remains a schedule. -/
namespace Pinwheel.Collective.Skew

open Classical Strobe Pooling
open Alternate (Tap Layer outward inward population Served Source released okAt askAt)
variable {bus n k t i j r d : Nat} {U : Type}
variable {sheets : U → Sheet n k 2} {lanes : U → Fin k → Fin 2 → Source bus}
variable {mode : Fin k → Duty} {lag : U → Lag}
variable {b : Fin k} {a : Fin 2} {u : U}

def both (x y : Line) : Line := fun i => x i ∧ y i

variable {x y : Line} {g : Nat → Prop} {last slots lead : Nat}

theorem Schedule.gate (clock : Schedule x (fun _ => True) lead t slots last n)
    (op : ∀ j, j < slots → Aperture y (t+12*j) (g j))
    (clear : ∀ j, j ≤ n → y (last+10*j+1)) :
    Schedule (both x y) g lead t slots last n := by
  refine ⟨fun i lo hi on => clock.start i lo hi on.1,?_,?_,?_,?_,?_⟩
  · intro j lt
    exact ⟨fun yes => ⟨(clock.cell j lt).core trivial,(op j lt).core yes⟩,
      fun no i lo hi on => (op j lt).block no i lo hi on.2⟩
  · exact fun j lt i lo hi on => clock.gap j lt i lo hi on.1
  · exact fun i lo hi on => clock.extra i lo hi on.1
  · exact fun j le => ⟨clock.clear j le,clear j le⟩
  exact fun j lt i lo hi on => clock.shut j lt i lo hi on.1

theorem stable {b : Prop} (good : ∀ i, t ≤ i → i < t+3 → (x i ↔ b)) : Aperture x t b := by
  exact ⟨(good _ (by omega) (by omega)).mpr,fun no i lo hi => mt (good i lo hi).mp no⟩

theorem Codes.out [Nonempty U] (go : Codes sheets lanes mode t) (clock : Early bus t n x) :
    Schedule (both x (net lanes lag b a))
      (fun j => (outward (fun _ _ => 0) (population sheets)).gate j (b,some a))
      7 (t+5) (n+1) (t+12*n+18) n := by
  apply clock.clock.gate
  · intro j fit
    apply stable
    intro i lo hi
    have le := Nat.le_of_lt_succ fit
    rw [go.granted le lo hi]
    simp only [outward,Options.send.early,Options.mergeAll.allow,Alternate.owners,okAt]
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact iff_of_false (fun h => Nat.lt_irrefl _ (h (Classical.choice ‹Nonempty U›)).choose)
        (fun h => Nat.lt_irrefl _ h.choose)
    exact ⟨fun h => ⟨lt,fun u => (h u).choose_spec⟩,fun h u => ⟨lt,h.choose_spec u⟩⟩
  exact fun _ _ => go.done (by omega)

theorem Codes.back (go : Codes sheets lanes mode t) (clock : Late bus t n x) :
    Schedule (both x (net lanes lag b 0))
      (fun j => (inward (fun _ _ => 0) (population sheets)).gate j b)
      13 (t+11) n (t+12*n+18) n := by
  apply clock.clock.gate
  · intro j lt
    apply stable
    intro i lo hi
    rw [go.asked lt lo hi]
    simp only [inward,Options.send.late,Options.mergeAll.need,Alternate.owners,askAt]
    exact ⟨fun h => ⟨lt,fun u => (h u).choose_spec⟩,fun h u => ⟨lt,h.choose_spec u⟩⟩
  exact fun _ _ => go.done (by omega)

theorem Early.both (a : Early bus t n x) (b : Early bus t n y) :
    Schedule (Skew.both x y) (fun _ => True) 7 (t+5) (n+1) (t+12*n+18) n := by
  exact a.clock.gate b.clock.cell b.clock.clear

end Pinwheel.Collective.Skew
