import Pinwheel.Collective.CoincidenceBasis

/-! Every token actually occurs in the negative bank. Infer the cost from the same eligibility assumptions as for the triangular bound. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Eligible Spans All chunk)
open Layers (cube member)
variable {s d k n p m : Nat} {x y : Label} {ds : List Nat} {fs : List (Label → Bool)}
variable {i j : Token} {is : List Token}

theorem asTest (h : x ∈ cube d) :
    (opposite s d x).a = queryBit ⟨s,x⟩ := by
  funext y
  simp [opposite,queryBit,member.mp h]

theorem allTests (e : ds.length = 2*m) (u : i ∈ tokens s ds)
    (c : ∀ b ∈ pack s ds, Coded n fs b) : Eligible n fs (queryBit i) := by
  induction m generalizing s ds
  · have a : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [a,tokens] at u
  rename_i m ih
  cases ds <;> simp at e
  rename_i d ds
  cases ds <;> simp at e
  · omega
  rename_i w ds
  rw [pack] at c
  have a := (c _ List.mem_cons_self).2
  rw [tokens,tokens,List.mem_append,List.mem_append] at u
  rcases u with u|u|u
  · obtain ⟨x,t,rfl⟩ := List.mem_map.mp u
    rw [←asTest t]
    exact a _ (List.mem_append_left _ (List.mem_map_of_mem t))
  · obtain ⟨x,t,rfl⟩ := List.mem_map.mp u
    rw [←asTest t]
    exact a _ (List.mem_append_right _ (List.mem_map_of_mem t))
  exact ih (by omega) u (fun b h => c b (List.mem_cons_of_mem _ h))

theorem leastWidth (a : p ≤ 2*m) (e : 1 ≤ k)
    (c : ∀ b ∈ plan m k p, Coded (k*(2*m)+p) fs b) : width m k p ≤ fs.length-1 := by
  apply tokenSize fs a e
  intro i t
  exact allTests (Rectangle.pieces a).1 t c

theorem leastColumns {h : Label → Bool} {u : Bool} (a : p ≤ 2*m) (e : 1 ≤ k)
    (c : ∀ b ∈ plan m k p, Coded (k*(2*m)+p) ((fun _ => u)::(fs++[h])) b) :
    width m k p ≤ fs.length := by
  have t : ∀ b ∈ plan m k p, Coded (k*(2*m)+p) (fs++[h]) b := by
    intro b v
    obtain ⟨p,q⟩ := c b v
    exact ⟨fun r s => Rectangle.strip (p r s),fun r s => Rectangle.strip (q r s)⟩
  simpa using leastWidth a e t

end Pinwheel.Collective.Coincidence
