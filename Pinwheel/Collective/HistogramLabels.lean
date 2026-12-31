import Pinwheel.Collective.HistogramOverlap

/-! Adding any one label. Given two different histograms with
the same price, concatenate i copies of one and p-i of the other.
There are p+1 different results even with identical padding. -/
namespace Pinwheel.Collective.Histogram

variable {u v w x y : Four} {g i j k n m : Int}
variable {p : Nat}

def Labelled (x y : Four) (g : Int) (p : Nat) :=
  ∃ f : Four → Fin p, ∀ u v, valid u g → valid v g →
    dot x u = dot x v → dot y u = dot y v → f u = f v → u = v

def line (u v : Four) (g m p i : Int) : Four :=
  ⟨i*u.h+(p-i)*v.h,i*u.b+(p-i)*v.b,i*u.a+(p-i)*v.a,
   i*u.z+(p-i)*v.z+(g-p*m)⟩

theorem legal (a : valid u m) (b : valid v m) (lo : 0 ≤ i) (hi : i ≤ n)
    (room : n*m ≤ g) : valid (line u v g m n i) g := by
  obtain ⟨hu,hh,hb,ha,hz⟩ := a
  obtain ⟨hv,vh,vb,va,vz⟩ := b
  have add {r s : Int} (x : 0 ≤ r) (y : 0 ≤ s) : 0 ≤ i*r + (n-i)*s :=
    Int.add_nonneg (Int.mul_nonneg lo x) (Int.mul_nonneg (by omega) y)
  refine ⟨?_,add hh vh,add hb vb,add ha va,Int.add_nonneg (add hz vz) (by omega)⟩
  dsimp [total,line] at hu hv ⊢
  grind

theorem priced (same : dot x u = dot x v) (g m n i : Int) :
    dot x (line u v g m n i) = n*dot x v + x.z*(g-n*m) := by
  dsimp [dot,line] at same ⊢
  grind

theorem distinct (ne : u ≠ v)
    (eq : line u v g m n i = line u v g m n j) : i = j := by
  apply Classical.byContradiction
  intro no
  apply ne
  have cancel (a b : Int) (e : i*a+(n-i)*b = j*a+(n-j)*b) : a = b := by
    have : (i-j)*(a-b) = 0 := by grind
    have := Int.mul_eq_zero.mp this
    omega
  simp only [line,Four.mk.injEq] at eq
  exact Four.ext (cancel _ _ eq.1) (cancel _ _ eq.2.1) (cancel _ _ eq.2.2.1)
    (cancel _ _ (by omega))

theorem overfull (f : Fin (p+1) → Fin p) (inj : Function.Injective f) : False := by
  have unique : ((List.finRange (p+1)).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (inj eq)) (List.nodup_finRange _)
  have le := unique.length_le_of_subset (l₂ := List.finRange p) (fun x _ => List.mem_finRange x)
  simp at le
  omega

theorem Labelled.forget (ok : Labelled x y g p) (room : p*m ≤ g) : Unique x y m := by
  obtain ⟨f,labels⟩ := ok
  intro u v hu hv a b
  apply Classical.byContradiction
  intro ne
  let seq := fun i : Fin (p+1) => line u v g m p i.val
  have validAll (i : Fin (p+1)) : valid (seq i) g := legal hu hv (by omega) (by omega) room
  apply overfull (fun i => f (seq i))
  intro i j eq
  have same := labels _ _ (validAll i) (validAll j)
    (by unfold seq; rw [priced a,priced a]) (by unfold seq; rw [priced b,priced b]) eq
  have ij := distinct ne same
  exact Fin.ext (Int.ofNat_inj.mp ij)

theorem Labelled.cap (ok : Labelled x y g p) (size : 3 ≤ k)
    (a : Box k x) (b : Box k y) : g < p*limit k := by
  apply Classical.byContradiction
  intro no
  have := bound size a b (ok.forget (m := limit k) (by omega))
  omega

theorem Labelled.window (ok : Labelled (chargeC n 1) (chargeE n 1) g p)
    (size : 2 ≤ n) : g < p*first n := by
  apply Classical.byContradiction
  intro no
  have := (overlapExact size).mp (ok.forget (m := first n) (by omega))
  omega

end Pinwheel.Collective.Histogram
