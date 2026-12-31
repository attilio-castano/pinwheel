import Pinwheel.Collective.HistogramBoard
import Pinwheel.Collective.HistogramHorizon

/-! Apply the alphabet bound to any way of timing two terminal
reports, even when the program can use the order of the slots. -/
namespace Pinwheel.Collective.Histogram

open Query Crossing

variable {A B : Type} {s : A → Prop} {r : B → Prop} {g m n u w d : Nat}
variable {x y i j t b : Nat} {intervals : Bool}
variable {v : Four}

def Scans (intervals : Bool) (t b g : Nat) :=
  ∃ read : Nat → Nat → Four, ∀ xs : List Slot, xs.length = g →
    ∃ x y, FitsTime intervals t b x y ∧ ∀ i j, x ≤ i → i < x+b → y ≤ j → j < y+b →
      read i j = bins xs

theorem peel (ok : valid v (g+1 : Nat)) : ∃ x, valid (v-bin x) g := by
  have a := ok
  unfold valid total at a
  by_cases h : 0 < v.h
  · exact ⟨(true,true),by
      change v.h-1+(v.b-0)+(v.a-0)+(v.z-0) = _ ∧
        0 ≤ v.h-1 ∧ 0 ≤ v.b-0 ∧ 0 ≤ v.a-0 ∧ 0 ≤ v.z-0
      omega⟩
  by_cases b : 0 < v.b
  · exact ⟨(false,true),by
      change v.h-0+(v.b-1)+(v.a-0)+(v.z-0) = _ ∧
        0 ≤ v.h-0 ∧ 0 ≤ v.b-1 ∧ 0 ≤ v.a-0 ∧ 0 ≤ v.z-0
      omega⟩
  by_cases c : 0 < v.a
  · exact ⟨(true,false),by
      change v.h-0+(v.b-0)+(v.a-1)+(v.z-0) = _ ∧
        0 ≤ v.h-0 ∧ 0 ≤ v.b-0 ∧ 0 ≤ v.a-1 ∧ 0 ≤ v.z-0
      omega⟩
  exact ⟨(false,false),by
    change v.h-0+(v.b-0)+(v.a-0)+(v.z-1) = _ ∧
      0 ≤ v.h-0 ∧ 0 ≤ v.b-0 ∧ 0 ≤ v.a-0 ∧ 0 ≤ v.z-1
    omega⟩

theorem scheduleOf (ok : valid v g) : ∃ xs, xs.length = g ∧ bins xs = v := by
  induction g generalizing v
  · refine ⟨[],rfl,?_⟩
    unfold valid total at ok
    exact (zero.mpr (by omega)).symm
  rename_i g ih
  obtain ⟨x,rest⟩ := peel ok
  obtain ⟨xs,len,row⟩ := ih rest
  refine ⟨x::xs,by simp [len],?_⟩
  rw [bins,row]
  change Four.mk ((bin x).h+(v.h-(bin x).h)) ((bin x).b+(v.b-(bin x).b))
      ((bin x).a+(v.a-(bin x).a)) ((bin x).z+(v.z-(bin x).z)) = v
  apply Four.ext <;> dsimp <;> omega

theorem cost (pos : 0 < b) :
    Scans intervals t b g ↔ (g+1)*(g+2)*(g+3) ≤ 3*(t/b)*(t/b-1) := by
  rw [← horizon (intervals := intervals) pos]
  constructor
  · rintro ⟨read,send⟩
    refine ⟨read,fun v good => ?_⟩
    obtain ⟨xs,len,rfl⟩ := scheduleOf good
    exact send _ len
  rintro ⟨read,send⟩
  refine ⟨read,fun xs len => ?_⟩
  exact send _ (len ▸ census xs)

def poolBudget (n g : Nat) := 4*(creditC n g+creditE n g)

def nominal (n g : Nat) (v : Four) :=
  (4*((n+1)*g-(dot (chargeC n 1) v).toNat),4*(n*g-(dot (chargeE n 1) v).toNat))

theorem scanBound (size : 2 ≤ n) (fit : (g : Int) < first n) :
    Scans true (poolBudget n g) 4 g := by
  refine ⟨fun i j => read n g 4 0 (i+4 : Nat) (i+4+5+(j+4) : Nat),?_⟩
  intro xs len
  have ok : valid (bins xs) g := len ▸ census xs
  refine ⟨(nominal n g (bins xs)).1,(nominal n g (bins xs)).2,?_,?_⟩
  · simp only [FitsTime,ite_true,nominal,poolBudget,creditC,creditE]
    omega
  intro i j a b c d
  have bound := budgets ok (n := n) (by omega)
  simp only [InBox,← Int.natCast_one,← Int.natCast_add,← Int.natCast_mul] at bound
  simp only [nominal] at a b c d
  apply readout ok fit (u := (i : Int) - (nominal n g (bins xs)).1)
    (w := (j : Int) - (nominal n g (bins xs)).2)
  all_goals simp only [nominal,← Int.natCast_one,← Int.natCast_add,← Int.natCast_mul] at * <;> omega

theorem flagship :
    Scans true 516108 4 1985 ∧ Scans true 204552 4 1985 ∧ ¬ Scans true 204551 4 1985 := by
  refine ⟨scanBound (n := 32) (by decide) (by decide),?_⟩
  rw [cost (by decide),cost (by decide)]
  decide +kernel

end Pinwheel.Collective.Histogram
