import Pinwheel.Collective.FlowBinaryControl

/-! Use one set bit of a desired nonzero label as a pivot. Conditional
flips from it are the same change of coordinates in both directions. -/
namespace Pinwheel.Collective.Flow.Binary

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {x y m : Mask ι} {b : Bool}
  {s u r : Pool ι} {w v : List (Bool × Mask ι)}
  [DecidableEq ι] {l : List ι}

abbrev Toggle (ι : Type) := ι → ι → List (Bool × Mask ι)

def shift (op : Toggle ι) (i : ι) (l : List ι) := l.flatMap (op i)

def Toggles (g : List ι) (op : Toggle ι) :=
  ∀ i j, i ≠ j → ∀ x, Does g (enroll x) (op i j) (enroll (controlled i j x))

variable {op : Toggle ι} {p : Nat}

def shear (i : ι) (l : List ι) (x : Mask ι) : Mask ι :=
  fun j => x j ^^ (x i && l.contains j)

theorem back (h : i ∉ l) : shear i l (shear i l x) = x := by
  funext j
  simp [shear,h]

theorem one_more (h : i ≠ j) (a : j ∉ l) :
    shear i l (controlled i j x) = shear i (j::l) x := by
  funext k
  cases e : x i
  · simp [shear,controlled,e]
  by_cases m : k = j
  · subst k
    simp [shear,controlled,e,at_i,away h,a]
  simp [shear,controlled,e,away h,away m,m]

theorem changed (c : Toggles g op) (n : l.Nodup) (h : i ∉ l) :
    Does g (enroll x) (shift op i l) (enroll (shear i l x)) := by
  induction l generalizing x
  · have e : shear i [] x = x := by funext j; simp [shear]
    rw [e]; exact Moves.nil
  rename_i j l ih
  obtain ⟨p,q⟩ := List.nodup_cons.mp n
  obtain ⟨t,u⟩ : i ≠ j ∧ i ∉ l := by simpa only [List.mem_cons,not_or] using h
  rw [shift,List.flatMap_cons,←shift,←one_more t p]
  exact (c _ _ t x).thenDo (ih q u)

omit [DecidableEq ι] in
theorem shifted (h : ∀ i j, (op i j).length = p) : (shift op i l).length = p*l.length := by
  simp [shift,List.length_flatMap,h,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem zero : shear i l nobody = nobody := by
  funext k; simp [shear,nobody]

theorem destination (c : Covers g) (h : g.filter y = i::l) (p : i ∉ l) :
    shear i l (solo i) = y := by
  funext k
  have t : k ∈ g.filter y ↔ y k = true := by simp [c k]
  rw [h,List.mem_cons] at t
  by_cases m : k = i
  · subst k
    have o : y i = true := t.mp (.inl rfl)
    simp [shear,solo,p,o]
  simp [shear,solo,beq_eq_false_iff_ne.mpr m]
  grind

theorem transport {α : Type} [DecidableEq α] {z d u : α} {f : α → α}
    (h : ∀ j, f (f j) = j) :
    f (InPlace.edit (f u) ⟨z,d,b⟩) = InPlace.edit u ⟨f z,f d,b⟩ := by
  have e (i : α) : f u = i ↔ u = f i := by
    constructor
    · rintro rfl; exact (h _).symm
    rintro rfl; exact h _
  unfold InPlace.edit InPlace.swap
  grind

end Pinwheel.Collective.Flow.Binary
