import Pinwheel.Collective.RevivalRead

/-! The two private charges telescope between any two data boundaries. -/
namespace Pinwheel.Collective.Revival

open Inhibit

variable {ι : Type} {g xs ys : List ι} {x y i j : ι} {u : Command ι}
  {s : States ι} {w v : List (Command ι)} {f : ι → ι} {enable : Bool}

theorem balance (h : data w) (g : List ι) (s : States ι) (i : ι) :
    let r := play g s w
    r.relayHits i + r.detectorHits i + (muted (s i)).toNat =
      w.length + (muted (r.finish i)).toNat := by
  induction w generalizing s
  · simp [play]
  rename_i u w ih
  have on := h u (by simp)
  have b := ih (fun v mem => h v (List.mem_cons_of_mem _ mem)) (next g u s)
  simp only [play,creditR,creditD,List.length_cons,listens,on,Bool.true_and]
  dsimp only at b
  cases muted (s i) <;> simp <;> omega

theorem reset_cost (g : List ι) (s : States ι) (w : List (Command ι)) (i : ι) :
    let r := play g s (w++[reset])
    r.relayHits i = (play g s w).relayHits i ∧
    r.detectorHits i = (play g s w).detectorHits i := by
  rw [concat]
  simp only [chain,play,plus,creditR,creditD,(quiet g _ reset rfl).1]
  simp [reset,muted,initial,listens]

theorem localBit (h : data w) (g : List ι) (i : ι) :
    let r := play g initial (w++[reset])
    r.relayHits i + r.detectorHits i = w.length + (muted ((play g initial w).finish i)).toNat := by
  obtain ⟨a,b⟩ := reset_cost g initial w i
  dsimp only
  rw [a,b]
  exact balance h g initial i

theorem atAddress [DecidableEq ι] {ops : List (Call ι)} (hx : x ∈ g) (ok : legal g ops)
    (i : ι) :
    let r := play g initial ((seed x :: lowerCalls g ops) ++ [reset])
    r.relayHits i + r.detectorHits i = slots g ops+1 ↔ i = evaluate x ops := by
  have h : data (seed x :: lowerCalls g ops) := by
    intro u mem
    rcases List.mem_cons.mp mem with rfl|tail
    · rfl
    · exact (lengths g ops).2 u tail
  have p := congrFun (seedAt hx ok) i
  dsimp only
  rw [localBit h,List.length_cons,(lengths g ops).1]
  unfold free hot at p
  simp
  grind

end Pinwheel.Collective.Revival
