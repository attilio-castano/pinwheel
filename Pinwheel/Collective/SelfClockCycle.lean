import Pinwheel.Collective.SelfClockFiber

/-! Break a cycle in three frames using the unused phase. -/
namespace Pinwheel.Collective.SelfClock

variable {K i j a b d n r t s k x y z : Nat}
  {q u v : Option Nat} {c : Frame} {w l h : List Frame}
  {xs ys : List Nat} {f g : Nat → Nat}

def rotate (xs : List Nat) (x y : Nat) := 0 :: (xs.erase x).erase y
def rename (f : Nat → Nat) (x i : Nat) := if i = 0 then f x else f i

structure Pivot (xs : List Nat) (f : Nat → Nat) (x y : Nat) : Prop where
  noZero : 0 ∉ xs
  left : x ∈ xs
  right : y ∈ xs
  back : f x < x
  up : y < x
  top : f y = x

theorem Pivot.pos (r : Pivot xs f x y) (hi : i ∈ xs) : 0 < i := by
  exact Nat.pos_of_ne_zero fun e => r.noZero (e ▸ hi)

theorem Pivot.length (p : Problem K xs f) (r : Pivot xs f x y) :
    (rotate xs x y).length + 1 = xs.length := by
  have hy : y ∈ xs.erase x := p.clean.mem_erase_iff.mpr ⟨Nat.ne_of_lt r.up,r.right⟩
  have a := List.length_pos_of_mem hy
  have b := List.length_erase_of_mem r.left
  simp only [rotate,List.length_cons,List.length_erase_of_mem hy]
  omega

theorem rotating (p : Problem K xs f) :
    i ∈ rotate xs x y ↔ i = 0 ∨ i ≠ y ∧ i ≠ x ∧ i ∈ xs := by
  simp [rotate, (p.clean.erase x).mem_erase_iff,p.clean.mem_erase_iff]

theorem Pivot.problem (p : Problem K xs f) (r : Pivot xs f x y) :
    Problem K (rotate xs x y) (rename f x) := by
  constructor
  · rw [rotate,List.nodup_cons]
    exact ⟨fun h => r.noZero (List.mem_of_mem_erase (List.mem_of_mem_erase h)),
      (p.clean.erase x).erase y⟩
  · intro i hi
    rcases (rotating p).mp hi with e|h
    · exact e ▸ Nat.lt_of_le_of_lt (Nat.zero_le x) (p.index x r.left)
    · exact p.index i h.2.2
  · intro i hi
    unfold rename
    split
    · exact p.target x r.left
    · rename_i ne
      exact p.target i (((rotating p).mp hi).resolve_left ne).2.2

def park (x y : Nat) := move x 0 ++ move y x

theorem Pivot.cost (r : Pivot xs f x y)
    (a : (rotate xs x y).length + 1 = xs.length)
    (h : w.length + scratch (rotate xs x y) ≤ 2 * (rotate xs x y).length) :
    (park x y ++ w).length + scratch xs ≤ 2 * xs.length := by
  have pos := r.pos r.left
  have up := r.up
  have b : scratch (rotate xs x y) = 1 := by simp [scratch,rotate]
  rw [b] at h
  simp [park,move,pos,Nat.not_lt.mpr (Nat.le_of_lt up),Nat.ne_of_lt up,scratch,r.noZero]
  omega

theorem park_other (K : Nat) (nx : i ≠ x) (ny : i ≠ y) :
    Maps K (park x y) i i 0 := by
  exact Maps.seq (move_other K 0 nx) (move_other K x ny)

theorem Pivot.start (p : Problem K xs f) (r : Pivot xs f x y) :
    Maps K (park x y) x 0 1 := by
  have pos := r.pos r.left
  have hk := p.index x r.left
  have aux := Maps.seq (move_price (i:=x) (show 0 < K by omega))
    (move_other K x (Nat.ne_of_lt (r.pos r.right)))
  simpa [park,fee,pos] using aux

theorem Pivot.follow (p : Problem K xs f) (r : Pivot xs f x y) :
    Maps K (park x y) y x 0 := by
  have aux := Maps.seq (move_other K 0 (Nat.ne_of_lt r.up)) (move_price (p.index x r.left))
  simpa [park,fee,Nat.not_lt.mpr (Nat.le_of_lt r.up)] using aux

theorem Pivot.act (p : Problem K xs f) (r : Pivot xs f x y)
    (s : Solves K (rotate xs x y) (rename f x) w) (hi : i ∈ xs) :
    Maps K (park x y ++ w) i (f i) (fee i (f i)) := by
  by_cases e : i = x
  · subst i
    have m := s.active 0 (by simp [rotate])
    simpa [rename,fee,r.back] using Maps.seq (r.start p) m
  by_cases d : i = y
  · subst i
    have m := s.keep x (p.index x r.left) (r.pos r.left)
      (by simp [rotating p,Nat.ne_of_gt (r.pos r.left)])
    rw [r.top]
    simpa [fee,Nat.not_lt.mpr (Nat.le_of_lt r.up)] using Maps.seq (r.follow p) m
  have m := s.active i ((rotating p).mpr (.inr ⟨d,e,hi⟩))
  simpa [rename,Nat.ne_of_gt (r.pos hi)] using Maps.seq (park_other K e d) m

theorem Pivot.close (p : Problem K xs f) (ih : Smaller K xs) (r : Pivot xs f x y) :
    Goal K xs f := by
  have a := r.length p
  obtain ⟨w,s⟩ := ih _ (by omega : (rotate xs x y).length < xs.length) _ (r.problem p)
  refine ⟨park x y ++ w, r.cost a s.budget, fun _ => r.act p s, ?_⟩
  intro i hi hp hn
  have nx : i ≠ x := fun e => hn (e ▸ r.left)
  have ny : i ≠ y := fun e => hn (e ▸ r.right)
  have m := s.keep i hi hp (by simp [rotating p,Nat.ne_of_gt hp,hn])
  exact Maps.seq (park_other K nx ny) m

end Pinwheel.Collective.SelfClock
