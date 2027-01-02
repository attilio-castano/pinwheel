import Pinwheel.Collective.SensorCost

/-! A decoder that attains every feasible point. It needs the
period but neither the first offset nor the delay. Use the shortest useful
prefix, reporting its first bit, OR of its interior and last bit. -/
namespace Pinwheel.Collective.Sensor

open Label

def useful (p : Nat) := if p = 3 then 5 else if p ≤ 5 then 4 else 3

def shrink (word : List Bool) :=
  match word with
  | [a,b,c,d,e] => [a, b || c || d, e]
  | [a,b,c,d] => [a, b || c, d]
  | xs => xs

def compress (p : Nat) (word : List Bool) := shrink (word.take (useful p))

def code : Label → List Bool
  | .odd => [false,false,false]
  | .even => [true,false,false]
  | .b32 => [true,true,false]
  | .a64 => [true,true,true]

variable {s p n limit : Nat} {x y : Label}

theorem code.unique (eq : code x = code y) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem cutBack (f : Nat → Bool) (le : useful p ≤ n) :
    compress p ((times s p n).map f) = shrink ((times s p (useful p)).map f) := by
  rw [compress,times,times,← List.map_take,← List.map_take,List.take_range,Nat.min_eq_left le]

theorem Basis.short (ok : Basis s p n) : useful p ≤ n := by
  rcases ok with ⟨_,rfl,_⟩|⟨_,rfl|rfl,_⟩|⟨(⟨_,rfl⟩|⟨_,rfl⟩),_⟩ <;> simp [useful] <;> assumption

theorem Basis.decode (ok : Basis s p n) (x : Label) :
    compress p ((times s p n).map (level x)) = code x := by
  rw [cutBack _ ok.short]
  rcases ok with ⟨rfl,rfl,_⟩|⟨(rfl|rfl),(rfl|rfl),_⟩|⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩ <;> cases x <;> decide +kernel

theorem universal (shape : Feasible s p) : Tolerates (times s p n) limit ↔
    ∀ (x : Label) (d : Nat), d ≤ limit →
      compress p ((times s p n).map (delayed x d)) = code x := by
  constructor
  · intro ok x d le
    by_cases zero : d = 0
    · subst d
      rw [show delayed x 0 = level x by
        funext i
        simp [delayed]]
      exact (ok.ideal.basis shape).decode x
    have within (k : Nat) (h : k ≤ limit) : Tolerates (times s p n) k :=
      fun a b i j hi hj => ok a b i j (Nat.le_trans hi h) (Nat.le_trans hj h)
    have low : limit < 2 := by
      apply Nat.lt_of_not_ge
      intro large
      exact neverTwo (bits:=n) (ticks:=p*n)
        ⟨s,p,n,shape,Nat.le_refl _,Nat.le_refl _,within _ large⟩
    rw [cutBack _ (ok.ideal.basis shape).short,show d=1 by omega]
    obtain ⟨rfl,h,_⟩ := (slipped shape).mp (within 1 (by omega))
    rcases h with rfl|rfl <;> cases x <;> decide +kernel
  intro answer x y i j hi hj eq
  apply code.unique
  rw [← answer x i hi,← answer y j hj,eq]

theorem Robust.lower {ts : List Nat} {k : Nat} (ok : Robust ts limit) (le : k ≤ limit) :
    Robust ts k := fun a b i j hi hj =>
  ok a b i j (fun t => Nat.le_trans (hi t) le) (fun t => Nat.le_trans (hj t) le)

theorem universalEach (shape : Feasible s p) : Robust (times s p n) limit ↔
    ∀ (x : Label) (d : Nat → Nat), (∀ t, d t ≤ limit) →
      compress p ((times s p n).map fun t => delayed x (d t) t) = code x := by
  constructor
  · intro ok x d le
    have ready := ok.uniform.ideal.basis shape
    rw [← ready.decode x,cutBack _ ready.short,cutBack _ ready.short]
    apply congrArg shrink
    apply List.map_congr_left
    intro t ht
    by_cases zero : limit = 0
    · simp [show d t = 0 by have := le t; omega,delayed]
    obtain ⟨rfl,rfl,_⟩ := (scattered shape).mp (ok.lower (by omega))
    apply steady x _ _ _ ht
    have low : limit < 2 := Nat.lt_of_not_ge fun large => stretch _ (ok.lower large)
    exact Nat.le_trans (le t) (by omega)
  intro answer x y i j hi hj eq
  apply code.unique
  rw [← answer x i hi,← answer y j hj,eq]

end Pinwheel.Collective.Sensor
