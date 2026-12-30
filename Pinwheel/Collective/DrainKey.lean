import Pinwheel.Collective.DrainReduce

/-! Two completion times identify the class of the final phase
on every run. They also identify both credit counts when the
panel has at most one representative of each class. -/
namespace Pinwheel.Collective.Feedback.Drain

def Separate (xs : List Row) :=
  ∀ i ∈ xs, ∀ j ∈ xs, key i = key j → i = j

def Readable (xs : List Row) :=
  ∀ i ∈ xs, ∀ j ∈ xs, ∀ l r m n : Nat, 1 ≤ l → 1 ≤ r → 1 ≤ m → 1 ≤ n →
    time i l r = time j m n → i = j ∧ l = m ∧ r = n

/-- Choose credits for one ambiguous pair of observations in each class. -/
def low (i : Row) := 10+(curve i).spentC-2*((curve i).join/12)
def high (i : Row) := 5+(curve i).spentE-(curve i).join/12

def full : List Row := [0,1,2,3,4,5,6,7,10,11,14,18]

def digit (i : Digit) : Row := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

variable {xs : List Row} {small : Lookup}

theorem share : ∀ i, 1 ≤ low i ∧ 1 ≤ high i ∧
    time i (low i) (high i) = (59+key i,70+key i) := by
  decide +kernel

theorem Readable.separates (good : Readable xs) : Separate xs := by
  intro i a j b same
  obtain ⟨x,y,u⟩ := share i
  obtain ⟨z,w,v⟩ := share j
  exact (good i a j b _ _ _ _ x y z w (by rw [u,v,same])).1

theorem readable (ok : Correct) (table : Fits small) : Readable xs ↔ Separate xs := by
  refine ⟨Readable.separates,?_⟩
  intro sep i a j b l r m n x y z w eq
  have id := sep i a j b (by rw [← recovers ok table i x y, ← recovers ok table j z w,eq])
  subst j
  obtain ⟨left,right⟩ := Prod.mk.inj eq
  exact ⟨rfl,Curve.unique (ok i).1 x y z w left right⟩

theorem bound (good : Readable xs) (once : xs.Nodup) : xs.length ≤ 12 := by
  have sep := good.separates
  have distinct : (xs.map key).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun a b ne eq => ne (sep _ a _ b eq)) once)
  have subset : xs.map key ⊆ List.range 12 := by
    intro n h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (Nat.mod_lt _ (by decide))
  simpa using distinct.length_le_of_subset subset

/-- Reject a pair of clocks outside the image of the chosen panel. -/
def decode (small : Lookup) (xs : List Row) (x y : Nat) : Option (Row × Nat × Nat) :=
  match xs.find? (fun i => key i == readKey small x y) with
  | none => none
  | some i =>
    let l := (curve i).readC x
    let r := (curve i).readE l y
    if 1 ≤ l ∧ 1 ≤ r ∧ time i l r = (x,y) then some (i,l,r) else none

theorem decode_time (ok : Correct) (table : Fits small) (sep : Separate xs) {i l r}
    (mem : i ∈ xs) (lo : 1 ≤ l) (hi : 1 ≤ r) :
    decode small xs (time i l r).1 (time i l r).2 = some (i,l,r) := by
  unfold decode
  rw [recovers ok table i lo hi]
  cases h : xs.find? (fun j => key j == key i)
  · have := List.find?_eq_none.mp h i mem
    simp at this
  rename_i j
  have test := List.find?_some h
  obtain rfl : j = i := sep _ (List.mem_of_find?_eq_some h) i mem (beq_iff_eq.mp test)
  obtain ⟨x,y⟩ := Curve.invert (ok j).1 lo hi
  simp [time,x,y,lo,hi]

theorem accepts {x y i l r}
    (h : decode small xs x y = some (i,l,r)) :
    i ∈ xs ∧ 1 ≤ l ∧ 1 ≤ r ∧ time i l r = (x,y) := by
  unfold decode at h
  split at h
  · contradiction
  rename_i j found
  dsimp only at h
  split at h
  · rename_i eq
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h) |>.imp id Prod.mk.inj
    exact ⟨List.mem_of_find?_eq_some found,eq⟩
  contradiction

theorem panel : Separate full ∧ full.Nodup ∧ full.length = 12 ∧ ∀ i, digit i ∈ full := by
  unfold Separate
  decide +kernel

end Pinwheel.Collective.Feedback.Drain
