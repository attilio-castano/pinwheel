import Pinwheel.Collective.FrontWidth

/-! Place one label at each legal wait and align the adjacent pair with the longest advances. -/
namespace Pinwheel.Collective.Front

open Synthesis

variable {k m h b i j l r z B : Int} {w f g : Map} {n t : Nat}

variable {P : Map}

/-- Rank i in the doubly infinite list of even residues. -/
def slot (m i : Int) := 2*i-i/m

def spaces (h b : Int) : Map := fun i => slot h (i+b)

theorem slot.period (pos : 0 < m) : Period m (2*m-1) (slot m) := by
  intro i
  unfold slot
  rw [Int.add_ediv_of_dvd_right (Int.dvd_refl _),Int.ediv_self (by omega)]; omega

theorem slot.first (lo : 0 ≤ i) (hi : i < m) : slot m i = 2*i := by
  simp [slot,Int.ediv_eq_zero_of_lt lo hi]

theorem slot.index (width : k = 2*m-1) (pos : 0 < m) (i) :
    even k (slot m i) = i ∧ even k (slot m i+1) = i+1 := by
  obtain ⟨z,l,r⟩ := window pos 0 i
  have rank := slot.period pos
  rw [← width] at rank
  have calendar := (even.calendar (by omega : 0 < k)).waits
  rw [show (k+1)/2 = m by omega] at calendar
  have eq : slot m i = 2*(i-z*m)+z*k := by
    have e := rank.retreat i z
    rw [slot.first (by omega) (by omega)] at e; omega
  rw [eq,calendar.translate,calendar.right,even.first (by omega) (by omega),
    even.first (by omega) (by omega)]; omega

theorem slot.sorted (pos : 0 < m) (lt : i < j) : slot m i < slot m j := by
  apply Int.lt_of_not_ge
  intro le
  have := (even.unit (2*m-1)).sorted _ _ le
  rw [(slot.index rfl pos i).1,(slot.index rfl pos j).1] at this; omega

theorem spaces.placement (pos : 0 < h) (b) : Placement (2*h-1) h (spaces h b) := by
  refine ⟨pos,fun i => slot.sorted pos (by omega : i+b < i+1+b),?_⟩
  intro i
  unfold spaces
  rw [show i+h+b = i+b+h by omega,slot.period pos]

theorem fixed (cal : Waits k m w) (wait : ∀ i, w (P i+1) = w (P i)+1) (n) :
    Carries k P P w n := by
  refine ⟨List.replicate n (advance w),List.length_replicate,?_,?_⟩
  · intro f mem
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
    exact ⟨advance.range _,fun i eq => by simp [advance,eq],advance.period cal.waits⟩
  intro i
  have still : advance w (P i) = P i := by simp [advance,wait]; omega
  induction n
  · rfl
  rename_i n ih
  rw [List.replicate_succ,run,List.foldl_cons,still]; exact ih

theorem spaces.active (pos : 0 < B) (small : B < h) (lo : 0 ≤ i) (hi : i < h) :
    spaces h (h-B) i = 2*(i+(h-B))-(if i < B then 0 else 1) := by
  unfold spaces
  split
  · rw [slot.first (by omega) (by omega)]; omega
  rw [show i+(h-B) = i-B+h by omega,slot.period (by omega),slot.first (by omega) (by omega)]; omega

theorem spaces.speed (pos : 0 < B) (small : B < h)
    (length : 2*B ≤ n ∨ (2*B-1 = n ∧ h ≤ 2*B)) :
    Speed h B (spaces h (h-B)) (spaces h (h-B)) n := by
  constructor
  intro i lo hi
  rw [spaces.active pos small (i := min _ _) (by omega) (by omega),spaces.active pos small lo hi]
  split <;> split <;> omega

theorem spaces.compile (pos : 0 < B) (small : B < h)
    (length : 2*B ≤ n ∨ (2*B-1 = n ∧ h ≤ 2*B)) :
    Universal (2*h-1) h B (spaces h (h-B)) (spaces h (h-B)) (even (2*h-1)) n := by
  have p := spaces.placement (by omega : 0 < h) (h-B)
  have cal := even.calendar (by omega : 0 < 2*h-1)
  apply p.all p cal _ (spaces.speed pos small length)
  apply Carries.room p p cal
  refine fixed cal ?_ n
  intro i
  obtain ⟨l,r⟩ := slot.index rfl (by omega : 0 < h) (i+(h-B))
  unfold spaces; omega

theorem spaces.optimal (pos : 0 < B) (small : B < h) :
    (∃ P Q, Placement (2*h-1) h P ∧ Placement (2*h-1) h Q ∧
      Universal (2*h-1) h B P Q (even (2*h-1)) n) ↔
      2*B ≤ n ∨ (2*B-1 = n ∧ h ≤ 2*B) := by
  constructor
  · rintro ⟨_,_,src,dst,all⟩
    exact half src dst rfl pos small small all
  intro duration
  have p := spaces.placement (by omega : 0 < h) (h-B)
  exact ⟨_,_,p,p,spaces.compile pos small duration⟩

end Pinwheel.Collective.Front
