import Pinwheel.Collective.DeadlineScores

/-! Explicit clock margins for count-only and labeled schedules. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}

def evenSlots (_ : Nat) := 0
def rawSlots (i : Nat) := i
def stagger (i : Nat) := 4*((i*i)/4+1-(42+i))

def Labeled (A m : Nat) (b : Nat → Nat) (g : Nat) := ∀ i j u,
  i < j → j ≤ m → 0 < u → u ≤ i → score A b i u + g ≤ score A b j u

theorem certify (pos : 0 < g)
    (one : ∀ i : Fin (m+1), 0 < i.val → b i.val + g ≤ 4*(A+i.val))
    (two : ∀ i j : Fin (m+1), 0 < i.val → i.val < j.val →
      4*(j.val-i.val)*i.val+b i.val+g ≤ 4*(A+j.val)+b j.val) : Gaps A m b g := by
  exact ⟨pos,fun i lo hi => one ⟨i,by omega⟩ lo,
    fun i j lo lt hi => two ⟨i,by omega⟩ ⟨j,by omega⟩ lo lt⟩

theorem labeled (h : Gaps A m b g)
    (diff : ∀ i j, 0 < i → i < j → j ≤ m → b j + g ≤ b i + 4*(j-i)) :
    Labeled A m b g := by
  intro i j u lt hi pos cap
  have := h.first i (by omega) (by omega)
  have := Nat.le_mul_of_pos_right (4*(A+i)) pos
  have := diff i j (by omega) lt hi
  have := Nat.le_mul_of_pos_right (4*(j-i)) pos
  have eq : 4*(A+j)*u = 4*(A+i)*u+4*(j-i)*u := by rw [← Nat.add_mul]; congr 1; omega
  unfold score
  omega

theorem fifteen : Gaps 42 15 evenSlots 4 := by
  apply certify <;> decide +kernel

theorem sixteen : Gaps 48 16 rawSlots 3 := by
  apply certify <;> decide +kernel

theorem twentyTwo : Gaps 42 22 stagger 4 := by
  apply certify <;> decide +kernel

theorem fifteenLabels : Labeled 42 15 evenSlots 4 := by
  apply labeled fifteen
  unfold evenSlots
  intros
  omega

theorem sixteenLabels : Labeled 48 16 rawSlots 3 := by
  apply labeled sixteen
  unfold rawSlots
  intros
  omega

end Pinwheel.Collective.Deadline
