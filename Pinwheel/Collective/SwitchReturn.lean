import Pinwheel.Collective.SwitchDate
import Pinwheel.Collective.SwitchSpare

/-! The minimum common time shift for a two-sided inverse of a phase program. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {qs : List (Option Nat)} {δ g : Nat → Nat}
  {F G : Nat → Nat}
  {a' : Nat → Nat}

def Within (n : Nat) (g : Nat → Nat) := ∀ i ∈ labels n, g i ∈ labels n

def Undo (n : Nat) (g : Nat → Nat) (a : Nat → Nat) :=
  Within n a ∧ (∀ i ∈ labels n, a (g i) = i) ∧ (∀ i ∈ labels n, g (a i) = i)


theorem Within.back (ok : Within n g) (inj : ((labels n).map g).Nodup) :
    ∃ r, Undo n g r := by
  have all : ∀ i : Nat, ∃ j, i ∈ labels n → j ∈ labels n ∧ g j = i := by
    intro i
    by_cases hi : i ∈ labels n
    · by_cases h : i ∈ (labels n).map g
      · obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
        exact ⟨j,fun _ => ⟨hj,eq⟩⟩
      have nd : (labels n).Nodup := List.nodup_range'
      have sub : (labels n).map g ⊆ (labels n).erase i := by
        intro k hk
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
        exact nd.mem_erase_iff.mpr ⟨fun eq => h (List.mem_map.mpr ⟨_,hj,eq⟩),ok j hj⟩
      have s := inj.length_le_of_subset sub
      rw [List.length_map,List.length_erase_of_mem hi] at s
      have := List.length_pos_of_mem hi
      omega
    · exact ⟨0,fun h => False.elim (hi h)⟩
  obtain ⟨r,inv⟩ := Classical.skolem.mp all
  refine ⟨r,fun i hi => (inv i hi).1,?_,fun i hi => (inv i hi).2⟩
  intro i hi
  exact distinct_out inj (inv _ (ok i hi)).1 hi (inv _ (ok i hi)).2

theorem can_extend (ok : Within n g) (can : ∀ i ∈ labels n, fee i (g i) ≤ δ i) :
    Forward n (extend n g δ) := by
  have core : ∀ i ∈ labels n, extend n g δ i = g i+δ i*(n+1) :=
    fun i hi => by simpa using copies g δ hi 0
  constructor
  · intro i hi; rw [core i hi]; exact (ahead_iff hi).mpr (can i hi)
  · intro i hi
    have o := label.mp (ok i hi)
    rw [core i hi,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (Nat.lt_succ_of_le o.2)]
    exact o.1
  · intro i hi u; rw [copies g δ hi,core i hi,Nat.add_mul,Nat.add_assoc]

def Cancels (n b : Nat) (F G : Nat → Nat) :=
  ∀ i ∈ labels n, ∀ u, G (F (i+u*(n+1))) = i+(b+u)*(n+1)

def inverseCost (a' δ : Nat → Nat) (b i : Nat) := b - δ (a' i)

theorem cancel_left (ok : Within n g) (pair : Undo n g a')
    (pay : ∀ i ∈ labels n, δ i + fee (g i) i ≤ b) :
    Cancels n b (extend n g δ) (extend n a' (inverseCost a' δ b)) := by
  intro i hi u
  rw [copies _ _ hi,copies _ _ (ok _ hi),pair.2.1 i hi,inverseCost,pair.2.1 i hi]
  have := pay i hi
  have e : b-δ i+(δ i+u) = b+u := by omega
  rw [e]

theorem cancel_right (pair : Undo n g a')
    (pay : ∀ i ∈ labels n, δ i + fee (g i) i ≤ b) :
    Cancels n b (extend n a' (inverseCost a' δ b)) (extend n g δ) := by
  intro i hi u
  rw [copies _ _ hi,copies _ _ (pair.1 _ hi),pair.2.2 i hi,inverseCost]
  have := pay _ (pair.1 _ hi)
  have e : δ (a' i)+(b-δ (a' i)+u) = b+u := by omega
  rw [e]

theorem reversible (ok : Within n g) (inj : ((labels n).map g).Nodup)
    (pay : ∀ i ∈ labels n, δ i + fee (g i) i ≤ b) :
    ∃ w G, Acts n w G ∧ Cancels n b (extend n g δ) G ∧ Cancels n b G (extend n g δ) := by
  obtain ⟨a',pair⟩ := ok.back inj
  have price : ∀ i ∈ labels n, fee i (a' i) ≤ inverseCost a' δ b i := by
    intro i hi
    have total := pay _ (pair.1 i hi)
    rw [pair.2.2 i hi] at total
    unfold inverseCost
    omega
  obtain ⟨w,exec⟩ := forward_iff.mp (can_extend pair.1 price)
  exact ⟨w,_,exec,cancel_left ok pair pay,cancel_right pair pay⟩

end Pinwheel.Collective.Switch
