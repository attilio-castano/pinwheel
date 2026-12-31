import Pinwheel.Collective.PackingCoprime

/-! Exact loss and minimum duration for every coprime family of nonunit periods. -/
namespace Pinwheel.Collective.Packing

open Cycle Stages Cadence Repair

variable {L d x y z j m n : Nat} {e : Nat → Nat} {s t r D : List Nat}
  {w : List Bool} {bs cs : List (List Nat)}

def Slots (D : List Nat) (L : Nat) (s : List Nat) (j n : Nat) :=
  ∃ w : List Bool, (∀ d ∈ D, loss d w ≤ s.count d) ∧ j ≤ loss L w ∧ w.length ≤ n

def Bins (L : Nat) (e : Nat → Nat) (s : List Nat) (n : Nat) :=
  ∃ bs : List (List Nat), bs.flatten.Perm s ∧ Fits L e bs ∧ L*bs.length ≤ n

theorem Basis.duration (h : Basis D L e) (valid : s ⊆ D) (n : Nat) :
    Slots D L s (price e s) n ↔ Bins L e s n := by
  constructor
  · rintro ⟨w,caps,priceMet,size⟩
    obtain ⟨bs,p,fit,budget⟩ := ((h.necessary valid caps).2 priceMet).2
    exact ⟨bs,p,fit,Nat.le_trans budget size⟩
  rintro ⟨bs,p,fit,budget⟩
  obtain ⟨len,_,cost,exactBill⟩ := h.sufficient valid p fit
  exact ⟨_,fun d hd => Nat.le_of_eq (exactBill d hd).symm, Nat.le_of_eq cost.symm,by rw [len]; exact budget⟩

theorem Basis.independent (h : Basis D L e) (valid : s ⊆ D) :
    Slots D L s (price e s) (L*s.length) := by
  apply (h.duration valid _).mpr
  refine ⟨s.map (fun d => [d]),?_,?_,by simp⟩
  · suffices (s.map (fun d => [d])).flatten = s by rw [this]
    clear valid
    induction s <;> simp_all
  intro b hb
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hb
  simpa using h.small x (valid mem)

/-- The maximum is attainable. For every deadline attaining it is equivalent
    to fitting the labels into that many whole frames. No alignment of the
    original schedule, or of its terminal state, is assumed. -/
theorem packing (cop : D.Pairwise Nat.Coprime) (big : Nonunits D) (many : 1 < D.length) :
    ∃ e, Basis D D.prod e ∧ ∀ s, s ⊆ D →
      (∀ w, (∀ d ∈ D, loss d w ≤ s.count d) → loss D.prod w ≤ price e s) ∧
      Slots D D.prod s (price e s) (D.prod*s.length) ∧
      ∀ n, Slots D D.prod s (price e s) n ↔ Bins D.prod e s n := by
  obtain ⟨e,h⟩ := basis cop big many
  exact ⟨e,h,fun _ valid => ⟨fun _ caps => (h.necessary valid caps).1,h.independent valid,h.duration valid⟩⟩

end Pinwheel.Collective.Packing
