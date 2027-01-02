import Pinwheel.Collective.SelfClockFrame

/-! Step through a search for the first forced position. -/
namespace Pinwheel.Collective.SelfClock

variable {K i j a b d n r t s k x y z : Nat}
  {q u v : Option Nat} {c : Frame} {w l h : List Frame}

theorem noMore (h : K ≤ b) : seek K c b = none := by
  apply missed.mpr
  intro i a e
  omega

theorem pass (h : forced c b = false) : seek K c b = seek K c (b+1) := by
  unfold seek
  congr 1
  funext i
  by_cases e : i = b
  · subst i
    simp [h]
  · have eq : (b ≤ i) = (b+1 ≤ i) := propext (by omega)
    simp only [eq]

theorem located (a : b < K) (hit : forced c b = true) :
    seek K c b = some b := by
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨by simp [hit],List.range b,(List.range (K-b-1)).map (fun i => b+(i+1)),?_,?_⟩
  · have eq := List.range_add (n:=b) (m:=K-b-1+1)
    rw [show b+(K-b-1+1)=K by omega] at eq
    rw [eq,List.range_succ_eq_map]
    simp [Function.comp_def]
  · intro i hi
    simp [Nat.not_le_of_lt (List.mem_range.mp hi)]

end Pinwheel.Collective.SelfClock
