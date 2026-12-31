import Pinwheel.Collective.PackingResidues

/-! A running bill plus a packing for the part settled at simultaneous grants. -/
namespace Pinwheel.Collective.Packing

open Cycle Stages Cadence Repair

variable {L d x y z j m n : Nat} {e : Nat → Nat} {s t r D : List Nat}
  {w : List Bool} {bs cs : List (List Nat)}

structure Ledger (D : List Nat) (L : Nat) (e : Nat → Nat) (w : List Bool)
    (bs : List (List Nat)) (r : List Nat) : Prop where
  fits : Fits L e bs
  space : L*bs.length ≤ w.count true + price e bs.flatten
  edge : L*bs.length = w.count true + price e bs.flatten → r = [] ∧ Free D w
  unpaid : loss L w ≤ price e bs.flatten + r.length

/-- If the joint loss ever falls a whole lap behind, it cannot recover.
    Until then the bill splits into paid bins and a recent remainder. -/
structure Report (D : List Nat) (L : Nat) (e : Nat → Nat) (w : List Bool) (s : List Nat) : Prop where
  valid : s ⊆ D
  exactBill : Exact D s w
  cap : loss L w ≤ price e s
  tight : price e s < loss L w + L →
    ∃ bs r, s.Perm (bs.flatten++r) ∧ Ledger D L e w bs r

theorem Report.initial (D : List Nat) (L : Nat) (e : Nat → Nat) : Report D L e [] [] := by
  refine ⟨by simp,fun d _ => rfl,Nat.le_refl 0,?_⟩
  intro _
  exact ⟨[],[],.refl _,by simp [Fits],Nat.le_refl 0,fun _ => ⟨rfl,fun d _ => Nat.dvd_zero _⟩,Nat.le_refl 0⟩

theorem Report.veto (ok : Report D L e w s) (h : Basis D L e) :
    Report D L e (w++[true]) s := by
  have pay : ∀ d, 0 < d → loss d (w++[true]) = loss d w := fun d pos => reject pos w 1
  have grow : (w++[true]).count true = w.count true + 1 := by simp
  refine ⟨ok.valid,?_,by rw [pay L h.whole]; exact ok.cap,?_⟩
  · intro d hd
    rw [pay d (h.pos _ hd),ok.exactBill d hd]
  rw [pay L h.whole]
  intro near
  obtain ⟨bs,r,perm,ledger⟩ := ok.tight near
  have := ledger.space
  refine ⟨bs,r,perm,ledger.fits,by omega,?_,?_⟩
  · intro eq
    omega
  rw [pay L h.whole]
  exact ledger.unpaid

theorem Report.busy (ok : Report D L e w s) (h : Basis D L e) (busy : ¬Free D w) :
    Report D L e (w++[false]) (s++extra D w) := by
  have add := h.floor (extraValid D w)
  have len : 0 < (extra D w).length := List.length_pos_iff.mpr (extraNonempty busy)
  have updateL := update h.whole w
  have le := (move L (w.count true) (loss L w)).2
  have fixed : (w++[false]).count true = w.count true := by simp
  refine ⟨List.append_subset.mpr ⟨ok.valid,extraValid _ _⟩,h.exactGrant ok.exactBill,?_,?_⟩
  · have := ok.cap
    rw [append]
    omega
  rw [append]
  intro near
  obtain ⟨bs,r,perm,ledger⟩ := ok.tight (by omega)
  have strict : L*bs.length < w.count true + price e bs.flatten :=
    Nat.lt_of_le_of_ne ledger.space (fun eq => busy (ledger.edge eq).2)
  refine ⟨bs,r++extra D w,by rw [← List.append_assoc]; exact perm.append_right _,ledger.fits,?_,?_,?_⟩
  · omega
  · intro eq
    omega
  rw [List.length_append]
  have := ledger.unpaid
  omega

end Pinwheel.Collective.Packing
