import Pinwheel.Collective.AddressCost

/-! One source per fall always suffices in the table model.
Give each first rejection a veto up to the next approval. -/
namespace Pinwheel.Collective.Address

open Classical Program.StreamingReady Pipeline Skew Team
open Strobe hiding hits
open Options (hits)
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}

noncomputable def starts (z : Line) (n : Nat) :=
  (List.range n).filter fun j => decide (falling z j)

def Stop (z : Line) (n j b : Nat) :=
  j ≤ b ∧ (b = n ∨ z b) ∧ ∀ i, j ≤ i → i < b → ¬z i

def Band (z : Line) (n j b : Nat) :=
  j < b ∧ b ≤ n ∧ Stop z n j b

variable {bs : Nat → Nat} {signals : Nat → Line}

theorem length (z : Line) (n : Nat) : (starts z n).length = hits (falling z) n := by
  induction n
  · rfl
  rename_i n ih
  unfold starts at *
  rw [List.range_succ,List.filter_append,List.length_append,ih,hits,Pooling.bit]
  split <;> simp_all

theorem mem : j ∈ starts z n ↔ j < n ∧ falling z j := by
  simp [starts]

theorem ends (first : j ∈ starts z n) : ∃ b, Band z n j b := by
  obtain ⟨lt,no,_⟩ := mem.mp first
  obtain ⟨b,⟨le,yes⟩,least⟩ := Pooling.leastOf (fun i => j ≤ i ∧ (i = n ∨ z i)) n
    ⟨by omega,Or.inl rfl⟩
  refine ⟨b,?_,least n ⟨by omega,.inl rfl⟩,le,yes,?_⟩
  · rcases Nat.eq_or_lt_of_le le with rfl|done
    · exact False.elim (no (yes.resolve_left (Nat.ne_of_lt lt)))
    exact done
  exact fun i low high y => (Nat.not_le_of_lt high) (least i ⟨low,.inr y⟩)

theorem plan (z : Line) (n : Nat) :
    ∃ bs : Nat → Nat, ∀ j ∈ starts z n, Band z n j (bs j) := by
  have ex : ∀ i, ∃ b, i ∈ starts z n → Band z n i b := by
    intro i
    by_cases yes : i ∈ starts z n
    · obtain ⟨b,s⟩ := ends yes
      exact ⟨b,fun _ => s⟩
    exact ⟨0,fun i => False.elim (yes i)⟩
  exact ⟨fun i => (ex i).choose,fun i => (ex i).choose_spec⟩

theorem cover (good : ∀ j ∈ starts z n, Band z n j (bs j))
    (lt : i < n) (no : ¬z i) : ∃ j ∈ starts z n, j ≤ i ∧ i < bs j := by
  induction i
  · have ok := mem.mpr (show 0 < n ∧ falling z 0 from ⟨lt,no,.inl rfl⟩)
    exact ⟨0,ok,Nat.le_refl _,(good 0 ok).1⟩
  rename_i i ih
  by_cases yes : z i
  · have ok := mem.mpr (show i+1 < n ∧ falling z (i+1) from ⟨lt,no,.inr yes⟩)
    exact ⟨_,ok,Nat.le_refl _,(good _ ok).1⟩
  obtain ⟨j,ok,le,high⟩ := ih (by omega) yes
  refine ⟨j,ok,by omega,?_⟩
  have stop := (good j ok).2.2.2.1
  rcases Nat.eq_or_lt_of_le high with eq|done
  · rw [← eq] at stop
    exact False.elim (no (stop.resolve_left (Nat.ne_of_lt lt)))
  exact done

theorem costed (good : ∀ j ∈ starts z (n+1), Band z (n+1) j (bs j))
    (sends : ∀ j ∈ starts z (n+1), Table (signals j) u e n (outside j (bs j))) :
    let xs := (starts z (n+1)).map signals
    Table (resolv xs) u e n z ∧ xs.length = hits (falling z) (n+1) := by
  refine ⟨?_,by simp [length]⟩
  intro j fit i lo hi
  change (∀ x ∈ List.map signals (starts z (n+1)), x i) ↔ z j
  simp only [List.forall_mem_map]
  constructor
  · intro openNow
    apply Classical.byContradiction
    intro no
    obtain ⟨a,m,l,r⟩ := cover good (Nat.lt_succ_of_le fit) no
    have h := (sends a m j fit i lo hi).mp (openNow a m)
    unfold outside at h
    omega
  intro yes a m
  apply (sends _ m j fit i lo hi).mpr
  by_cases lt : j < a
  · exact .inl lt
  exact .inr (Nat.le_of_not_gt (fun hi =>
    (good a m).2.2.2.2 _ (Nat.le_of_not_gt lt) hi yes))

def rect (u : Fin 256) (e j b : Nat) : Line :=
  fun t => t < after u e j + 2 ∨ after u e b + 2 < t

theorem blocked (u : Fin 256) (e j b : Nat) :
    Mirror.Blocked (rect u e j b) (after u e j+2) (after u e b+2) := by
  exact ⟨⟨id,fun _ => Nat.le_refl _,fun i => Nat.le_succ i⟩,fun _ => Iff.rfl⟩

theorem optimal (z : Line) (size : 3 ≤ u.val) (e n : Nat) :
    ∃ xs, (∀ x ∈ xs, Solid x) ∧ Table (resolv xs) u e n z ∧
      xs.length = hits (falling z) (n+1) := by
  obtain ⟨bs,ok⟩ := plan z (n+1)
  have r : 7 ≤ stride u := by unfold stride; omega
  let s : Nat → Line := fun j => rect u e j (bs j)
  refine ⟨(starts z (n+1)).map s,?_,costed (signals := s) ok fun j _ =>
    interval (blocked _ _ _ _) (by omega) (by omega)⟩
  intro x m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  exact ⟨_,_,blocked u e j (bs j)⟩

theorem oddCost (n : Nat) :
    hits (falling (fun j => j%2 = 1)) n = (n+1)/2 := by
  induction n
  · rfl
  rename_i n ih
  rw [hits,ih,Pooling.bit,falling]
  split <;> omega

end Pinwheel.Collective.Address
