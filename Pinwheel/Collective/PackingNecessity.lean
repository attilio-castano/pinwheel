import Pinwheel.Collective.PackingLedger

/-! On a calendar attaining the price bound, the schedule itself certifies a feasible packing. -/
namespace Pinwheel.Collective.Packing

open Cycle Stages Cadence Repair

variable {L d x y z j m n : Nat} {e : Nat → Nat} {s t r D : List Nat}
  {w : List Bool} {bs cs : List (List Nat)}

theorem Report.grant (ok : Report D L e w s) (h : Basis D L e) (f : Free D w) :
    Report D L e (w++[false]) s := by
  have div := h.common ok.valid ok.exactBill f
  have stepL := update h.whole w
  have cap : loss L (w++[false]) ≤ price e s := by
    rw [stepL]
    exact grantCap (m := 0) ok.cap div (Nat.dvd_zero _)
  refine ⟨ok.valid,?_,cap,?_⟩
  · intro d hd
    rw [h.keep f hd,ok.exactBill _ hd]
  intro near
  have prev : price e s < loss L w + L := by
    apply Nat.lt_of_not_le
    intro le
    have := grantCap le div (Nat.dvd_refl L)
    omega
  obtain ⟨bs,r,p,ledger⟩ := ok.tight prev
  have eq := reorder (e := e) p
  rw [append] at eq
  have valid := (List.append_subset.mp (p.symm.subset.trans ok.valid)).2
  have slack : price e r < L+r.length := by have := ledger.unpaid; omega
  have paid : L ∣ w.count true + price e bs.flatten + price e r := by
    rw [Nat.add_assoc,← eq]
    exact div
  obtain ⟨cs,q,fit,budget⟩ := h.store valid slack ledger.fits ledger.space
    (fun ne => Nat.lt_of_le_of_ne ledger.space (fun eq => ne (ledger.edge eq).1)) paid
  have same := reorder (e := e) (p.trans q)
  refine ⟨cs,[],by rw [List.append_nil]; exact p.trans q,fit,?_,fun _ => ⟨rfl,h.freeMore f⟩,?_⟩
  · rw [← same,eq,← Nat.add_assoc]
    simpa using budget
  simpa [← same] using cap

theorem Basis.report (h : Basis D L e) (w : List Bool) : ∃ s, Report D L e w s := by
  suffices ∀ v : List Bool, ∃ s, Report D L e v.reverse s by simpa using this w.reverse
  intro v
  induction v
  · exact ⟨[],Report.initial _ _ _⟩
  rename_i b v ih
  obtain ⟨s,ok⟩ := ih
  rw [List.reverse_cons]
  cases b
  · by_cases free : Free D v.reverse
    · exact ⟨s,ok.grant h free⟩
    exact ⟨_,ok.busy h free⟩
  exact ⟨s,ok.veto h⟩

theorem Basis.necessary (h : Basis D L e) (valid : t ⊆ D)
    (caps : ∀ d ∈ D, loss d w ≤ t.count d) :
    loss L w ≤ price e t ∧ (price e t ≤ loss L w →
      Exact D t w ∧ ∃ bs, bs.flatten.Perm t ∧ Fits L e bs ∧ L*bs.length ≤ w.length) := by
  obtain ⟨s,ok⟩ := h.report w
  have cover : ∀ d, s.count d ≤ t.count d := by
    intro d
    by_cases mem : d ∈ s
    · rw [ok.exactBill d (ok.valid mem)]
      exact caps d (ok.valid mem)
    rw [List.count_eq_zero_of_not_mem mem]
    exact Nat.zero_le _
  obtain ⟨le,eq⟩ := h.compare valid cover
  have upper := ok.cap
  refine ⟨by omega,?_⟩
  intro full
  have matchBill := eq (by omega)
  refine ⟨fun d hd => by rw [← matchBill.count_eq,ok.exactBill d hd],?_⟩
  obtain ⟨bs,r,perm,ledger⟩ := ok.tight (by have := h.whole; omega)
  have lower := h.floor (List.append_subset.mp (perm.symm.subset.trans ok.valid)).2
  have cost := reorder (e := e) perm
  rw [append] at cost
  have := ledger.unpaid
  have empty : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst r
  rw [List.append_nil] at perm
  refine ⟨bs,perm.symm.trans matchBill,ledger.fits,?_⟩
  have := ledger.space
  have := volume w
  have bound : loss L w ≤ w.count false := Nat.sub_le _ _
  omega

end Pinwheel.Collective.Packing
