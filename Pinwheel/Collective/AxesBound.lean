import Pinwheel.Collective.AxesMonotone

/-! No one-slot conjunction preserving the first response can remove the last auxiliary column. -/
namespace Pinwheel.Collective.Axes

open Rectangle (Label Box Board dot sum size mass whole matrix votes hits active Correct)
variable {n d e : Nat} {x z y u v : Label} {l : List Box} {r q : Box}
open Rectangle (collapse Supported Wired)
open Coincidence (Banks hit Coded)
variable {fs : List (Label → Bool)} {b : Banks}

def Works (n : Nat) (b : Banks) :=
  ∀ x y : Label, x.length = n → y.length = n → hit b x y = dot x y

theorem product (t : x.length = y.length) : dot (x++z) (y++v) = (dot x y ^^ dot z v) := by
  rw [Rectangle.dotStep (d:=x.length),List.take_left,List.drop_left,t,List.take_left,List.drop_left]

theorem unit (h : 0 < n) : ∃ x : Label, x.length = n ∧ dot x x = true := by
  refine ⟨true::zero (n-1),by rw [List.length_cons,zeros]; omega,?_⟩
  rw [dot,rightZero]
  rfl

theorem bound (p : 0 < d) (q : 0 < e) (h : Fixed d e b.first)
    (c : Coded (d+e) fs b) (s : Works (d+e) b) : 2^d-1+(2^e-1)+1 ≤ fs.length-1 := by
  apply Nat.le_of_not_lt
  intro u
  obtain ⟨x,a,t⟩ := unit p
  obtain ⟨z,v,r⟩ := unit q
  have j : (x++zero e).length = d+e := by simp [zeros,a]
  have k : (x++z).length = d+e := by simp [a,v]
  have w : hit b (x++zero e) (x++z) = true := by
    rw [s _ _ j k,product rfl,t,zero,Rectangle.dotZero,Bool.xor_false]
  have y := bothStay c (contained h c.1 (by omega) a v) j k w
  rw [s _ _ k k,product rfl,t,r] at y
  contradiction

theorem realColumns {u : Bool} {f : Label → Bool}
    (p : 0 < d) (q : 0 < e) (h : Fixed d e b.first)
    (c : Coded (d+e) ((fun _ => u)::(fs++[f])) b) (s : Works (d+e) b) :
    2^d+2^e-1 ≤ fs.length := by
  have v : Coded (d+e) (fs++[f]) b :=
    ⟨fun r t => Rectangle.strip (c.1 r t),fun r t => Rectangle.strip (c.2 r t)⟩
  have w := bound p q h v s
  rw [List.length_append,List.length_singleton] at w
  have i : 0 < 2^d := Nat.pow_pos (by decide)
  have j : 0 < 2^e := Nat.pow_pos (by decide)
  omega

end Pinwheel.Collective.Axes
