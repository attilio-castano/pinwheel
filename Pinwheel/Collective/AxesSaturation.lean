import Pinwheel.Collective.AxesProject

/-! Equality in the total bound leaves no idle predicates or repeated active cells. -/
namespace Pinwheel.Collective.Axes

open Rectangle (Label Box Board dot sum size mass whole matrix votes hits active Correct)
variable {n d e : Nat} {x z y u v : Label} {l : List Box} {r q : Box}

theorem sum :
    (left d e l).length + (right d e l).length =
      (l.filter fun r => frontVote d e r || backVote d e r).length := by
  induction l
  · rfl
  rename_i r l ih
  unfold left right at ih ⊢
  cases u : frontVote d e r <;> cases v : backVote d e r <;> simp [u,v] <;> omega

theorem saturated (h : Split d e l) (u : l.length ≤ 2^d-1+(2^e-1)) :
    (left d e l).length ≤ 2^d-1 ∧ ∀ r ∈ l, frontVote d e r = true ∨ backVote d e r = true := by
  let f := fun r => frontVote d e r || backVote d e r
  obtain ⟨a,b⟩ := prices h
  have v := List.length_filter_le f l
  have t : (left d e l).length + (right d e l).length = (l.filter f).length := sum
  refine ⟨by omega,?_⟩
  have e : (l.filter f).length = l.length := by omega
  simpa [f] using List.length_filter_eq_length_iff.mp e

theorem covered (h : Split d e l) (u : l.length ≤ 2^d-1+(2^e-1)) (p : z.length = e)
    (a : x.length = d) (b : y.length = d) :
    ((left d e l).countP (fun r => (lift e z r).holds x y)) ≤ 1 := by
  have v := packed (firstAxis h p) (by simpa using (saturated h u).1) a b
  simpa only [List.countP_map,Function.comp_def] using v

theorem forced {p : Box → Bool} (h : l.countP p ≤ 1)
    (a : r ∈ l) (b : q ∈ l) (u : p r = true) (v : p q = true) : r = q := by
  induction l
  · simp at a
  rename_i f l ih
  rw [List.countP_cons] at h
  rcases List.mem_cons.mp a with rfl|a <;> rcases List.mem_cons.mp b with rfl|b
  · rfl
  · have t : 0 < l.countP p := List.countP_pos_iff.mpr ⟨_,b,v⟩
    rw [if_pos u] at h
    omega
  · have t : 0 < l.countP p := List.countP_pos_iff.mpr ⟨_,by assumption,u⟩
    rw [if_pos v] at h
    omega
  exact ih (by omega) a b

end Pinwheel.Collective.Axes
