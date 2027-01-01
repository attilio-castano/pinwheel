import Pinwheel.Collective.CoincidenceShared

/-! Compress all the rectangles in a slot using one physical alphabet, independent of the number of ports. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot Spans All Eligible Wired)
variable {n w m : Nat} {x y : Label} {r q : Box} {b : Banks} {bs : List Banks}
  {fs : List (Label → Bool)} {f h p v u : Label → Bool}

def project (n : Nat) (fs : List (Label → Bool)) (b : Banks) :=
  Rectangle.collapse n (atoms fs) (pairs b)

theorem oneWidth (s : Coded n fs b) (e : Solves n [b]) :
    2^n-1 ≤ dim (fs.length-1) := by
  have u : Rectangle.Correct n [pairs b] := e.product
  have h : Rectangle.Supported n (freedom fs) (pairs b) := by
    intro r t y c a
    rcases coverage s t with z|z
    · have k := Rectangle.pure u r t _ (List.length_replicate (a:=false))
        (z _ List.length_replicate) _ c a
      rw [Rectangle.dotZero] at k
      contradiction
    exact z
  have k : Rectangle.Correct n [Rectangle.collapse n (freedom fs) (pairs b)] := by
    intro x y p q
    simp only [Rectangle.read,Rectangle.compressed h p q,Rectangle.single u p q,Bool.xor_false]
  simpa only [Rectangle.collapse,List.length_map,dimension] using Rectangle.oneGroup k

theorem compressed (s : ∀ b ∈ bs, Coded n fs b) (a : x.length = n) (c : y.length = n) :
    Rectangle.read (bs.map (project n fs)) x y = parity bs x y := by
  induction bs
  · rfl
  rename_i b bs ih
  rw [List.map_cons,Rectangle.read,project,Rectangle.compressed (span (s b List.mem_cons_self)) a c,
    bothYes,ih (fun _ e => s _ (List.mem_cons_of_mem _ e)),parity]

theorem widthTime (s : ∀ b ∈ bs, Coded n fs b) (e : Solves n bs) :
    2^n ≤ (3+6*(dim (fs.length-1)+1))^bs.length := by
  have u : Rectangle.Correct n (bs.map (project n fs)) :=
    fun x y a c => (compressed s a c).trans (e x y a c)
  have z : Rectangle.entries (bs.map (project n fs)) =
      List.replicate bs.length (3+6*(dim (fs.length-1)+1)) := by
    clear e u s
    induction bs <;> simp_all only [Rectangle.entries,List.map_cons,List.map_nil,List.length_cons,
      List.length_nil,List.replicate_succ,List.replicate_zero,project,Rectangle.collapse,atoms,
      List.length_map,dimension]
  simpa only [z,Rectangle.copies.2] using Rectangle.product u

end Pinwheel.Collective.Coincidence
