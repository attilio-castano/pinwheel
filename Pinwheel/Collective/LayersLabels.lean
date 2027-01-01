import Pinwheel.Collective.LayersDrop
import Pinwheel.Collective.HandoffPath

/-! The whole middle layer is a legal address book for the bidirectional handoff. -/
namespace Pinwheel.Collective.Layers

variable {n k r i j : Nat} {b : Bool}
  {x y : Word} {A B : Family} {L : List Family}

def bits (x : Word) (j : Nat) : Bool := x[j]?.getD false

def taps (n : Nat) (x : Word) := (List.range n).map (bits x)

def tell (x : Word) := x.map (fun b => if b then Offer.one else Offer.zero)

theorem sent (x : Word) : marks (tell x) = x := by
  induction x
  · rfl
  · rename_i b x ih
    cases b <;> simp [tell] at ih ⊢ <;> simp [marks,ih]

theorem readback (x : Word) : taps x.length x = x := by
  induction x
  · rfl
  · rename_i b x ih
    simp only [taps,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    unfold taps bits at ih
    simpa [bits,Function.comp_def] using ih

theorem map_sub {ι : Type} (xs : List ι) (f g : ι → Bool) :
    sub (xs.map f) (xs.map g) ↔ (∀ i ∈ xs, f i → g i) := by
  induction xs
  · simp [sub]
  · rename_i i xs ih
    simp [sub,ih]

theorem width (h : x ∈ layer n) : x.length = n := by
  exact member.mp (List.mem_filter.mp h).1

theorem distinct (n : Nat) : Handoff.Distinct bits (layer n) (List.range n) := by
  intro x hx y hy code
  have h : sub (taps n x) (taps n y) := (map_sub _ _ _).mpr code
  have tx : taps n x = x := by rw [←width hx,readback]
  have ty : taps n y = y := by rw [←width hy,readback]
  rw [tx,ty] at h
  exact same n x hx y hy h

theorem sharp (hx : x ∈ layer n) (hy : y ∈ layer n) :
    survives (tell x) y ↔ x = y := by
  rw [recover (by simp [tell,width hx,width hy]),sent]
  exact ⟨same n x hx y hy,fun eq => eq ▸ refl x⟩

theorem codebook : (layer 10).length = 252 ∧ (layer 10).Nodup ∧
    Handoff.Distinct bits (layer 10) (List.range 10) := by
  exact ⟨ten,layer_unique _,distinct _⟩

end Pinwheel.Collective.Layers
