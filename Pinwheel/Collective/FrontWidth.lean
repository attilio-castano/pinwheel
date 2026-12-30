import Pinwheel.Collective.FrontMotion

/-! Repeated comparisons with previous turns force many wait positions in a short interval. -/
namespace Pinwheel.Collective.Front

open Synthesis

variable {k m h b i j l r z B : Int} {w f g : Map} {n t : Nat}

variable {P Q : Map} {a : Int} (src : Placement k h P)
  (dst : Placement k h Q) (cal : Waits k m w) (ok : Universal k h B P Q w n)
include src dst cal ok

theorem pressure (size : 0 ≤ B) (lo : 0 ≤ i) (hi : i+B < h)
    (pos : 0 ≤ a) (close : a*(k-h) < B) :
    B+a*(h-m) < w (Q (i+B)+1)-w (P i) := by
  obtain ⟨room,speed⟩ := (universal_iff src dst cal size).mp ok
  have fast := speed.top i lo (by omega)
  rw [Int.min_eq_right (by omega)] at fast
  have := Int.mul_nonneg pos (Int.le_of_lt src.labels)
  rw [Int.mul_sub] at close ⊢
  apply Int.lt_of_not_ge
  intro tooFew
  have slow := room.slow (i-a*h) (i+B) (by omega) (by
    rw [src.turn.retreat,cal.waits.retreat]; omega)
  rw [src.turn.retreat] at slow; omega

theorem pressure_span (size : 0 ≤ B) (lo : 0 ≤ i) (hi : i+B < h)
    (pos : 0 ≤ a) (close : a*(k-h) < B) :
    B+a*(h-m) < w (P i+n+1)-w (P i) := by
  have := pressure src dst cal ok size lo hi pos close
  have fast := ((universal_iff src dst cal size).mp ok).2.top i lo (by omega)
  rw [Int.min_eq_right (by omega)] at fast
  have := cal.unit.sorted (Q (i+B)+1) (P i+n+1) (by omega); omega

theorem noGap (eq : k = h) (forced : m < h) (positive : 0 < B) (small : B < h) : False := by
  have := pressure_span src dst cal ok (by omega) (i := 0) (by omega) (by omega)
    (a := n+1) (by omega) (by rw [eq,Int.sub_self,Int.mul_zero]; omega)
  have := cal.unit.bound (show P 0 ≤ P 0+n+1 by omega)
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ h-m by omega) (show 0 ≤ (n : Int)+1 by omega)
  rw [Int.mul_one] at this; omega

omit src dst cal ok

variable {d s : Int}

private theorem residual (width : k = 2*m-1) (pos : 0 < k) (lo : 0 ≤ r) (hi : r < m)
    (count : r < even k (i+s+1)-even k i) (short : s < 2*r) :
    s = 2*r-1 ∧ k-2*r+1 ≤ i%k ∧ i%k < k ∧ i%k%2 = 0 := by
  have rep := (even.calendar pos).waits
  have cap := Int.emod_lt_of_pos i pos
  have low := Int.emod_nonneg i (by omega : k ≠ 0)
  have nonneg : 0 ≤ s := by
    apply Int.le_of_not_gt
    intro neg
    have := (even.unit k).sorted (i+s+1) i (by omega); omega
  have eq : i+s+1 = i%k+s+1+i/k*k := by
    have := Int.emod_add_mul_ediv i k
    rw [Int.mul_comm k] at this; omega
  rw [eq,rep.translate,rep.reduce i,even.first low (by omega)] at count
  by_cases small : i%k+s+1 ≤ k
  · rw [even.first (by omega) small] at count; omega
  rw [show i%k+s+1 = i%k+s+1-k+k by omega,rep,
    even.first (by omega) (by omega)] at count
  omega

theorem rare (width : k = 2*m-1) (pos : 0 < k) (lo : 0 ≤ r) (hi : r < m)
    (count : d*m+r < even k (i+s+1)-even k i) (short : s < d*k+2*r) :
    s = d*k+2*r-1 ∧ k-2*r+1 ≤ i%k ∧ i%k < k ∧ i%k%2 = 0 := by
  have rep := (even.calendar pos).waits
  rw [show i+s+1 = i+(s-d*k)+1+d*k by omega,rep.translate,
    show (k+1)/2 = m by omega] at count
  have := residual (s := s-d*k) (i := i) width pos lo hi (by omega) (by omega)
  omega

theorem Placement.distinct (p : Placement k h P) (lo : 0 ≤ i) (hi : i < h)
    (start : 0 ≤ j) (stop : j < h) (eq : P i%k = P j%k) : i = j := by
  rcases Int.lt_trichotomy i j with lt|e|gt
  · have := p.gap (Int.le_of_lt lt)
    have := p.gap (show j ≤ i+h by omega)
    rw [p.turn] at this
    exact (apart (by omega) (by omega) eq).elim
  · exact e
  have := p.gap (Int.le_of_lt gt)
  have := p.gap (show i ≤ j+h by omega)
  rw [p.turn] at this
  exact (apart (by omega) (by omega) eq.symm).elim

private theorem enough (p : Placement k h P) (size : 0 ≤ B) (small : B < h)
    (near : ∀ i, 0 ≤ i → i+B < h →
      k-2*r+1 ≤ P i%k ∧ P i%k < k ∧ P i%k%2 = 0) : h-B ≤ r := by
  let I := Fin (h-B).toNat
  have limits (i : I) := near i (by omega) (by have := i.isLt; omega)
  let cage : I → Fin r.toNat := fun i =>
    ⟨((k-1-P i%k)/2).toNat,by have := limits i; omega⟩
  have inj : Function.Injective cage := by
    intro i j eq
    have := limits i; have := limits j
    have := congrArg Fin.val eq
    dsimp [cage] at this
    have := i.isLt; have := j.isLt
    have := p.distinct (i := i) (j := j) (by omega) (by omega) (by omega) (by omega) (by omega)
    apply Fin.ext; omega
  have nd : ((List.finRange (h-B).toNat).map cage).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (inj eq)) (List.nodup_finRange _)
  have len := nd.length_le_of_subset (l₂ := List.finRange r.toNat) (fun x _ => List.mem_finRange x)
  have := near 0 (by omega) (by omega)
  have len' : (h-B).toNat ≤ r.toNat := by simpa [I] using len
  omega

theorem cost (s : Placement k h P) (target : Placement k h Q)
    (width : k = 2*m-1) (size : 0 ≤ B) (small : B < h)
    (pos : 0 ≤ a) (close : a*(k-h) < B)
    (splitCost : B+a*(h-m) = d*m+r) (lo : 0 ≤ r) (hi : r < m)
    (program : Universal k h B P Q (even k) n) :
    d*k+2*r ≤ n ∨ (d*k+2*r-1 = n ∧ h-B ≤ r) := by
  have kp : 0 < k := by have := s.size; omega
  have wheel : Waits k m (even k) := by
    have z := even.calendar kp
    rwa [show (k+1)/2 = m by omega] at z
  by_cases long : d*k+2*r ≤ n
  · exact .inl long
  have few (i) (l : 0 ≤ i) (u : i+B < h) := rare width kp lo hi
    (i := P i) (s := n) (d := d) (by
      rw [← splitCost]; exact pressure_span s target wheel program size l u pos close) (by omega)
  right
  refine ⟨(few 0 (by omega) (by omega)).1.symm,?_⟩
  exact enough s size small (fun i l u => (few i l u).2)

theorem half (s : Placement k h P) (target : Placement k h Q)
    (width : k = 2*m-1) (pos : 0 < B) (small : B < h) (room : B < m)
    (program : Universal k h B P Q (even k) n) :
    2*B ≤ n ∨ (2*B-1 = n ∧ h ≤ 2*B) := by
  have := cost s target width (by omega) small (a := 0) (by omega) (by simp; omega)
    (d := 0) (r := B) (by simp) (by omega) room program
  rw [Int.zero_mul] at this; omega

end Pinwheel.Collective.Front
