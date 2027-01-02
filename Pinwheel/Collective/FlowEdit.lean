import Pinwheel.Collective.FlowCoordinates

/-! An edit acts on at most two points of the state space.
It compiles to three simultaneous updates, regardless of their distance. -/
namespace Pinwheel.Collective.Flow.InPlace

open Logic Colors

variable {n : Nat} {a b x y : SetOf n} {i j : Fin n} {m : Bool}

def equal (x y : SetOf n) : Decidable (x = y) :=
  decidable_of_iff (∀ j, x j = y j) ⟨fun h => funext h,fun e j => congrFun e j⟩

local instance instDec : DecidableEq (SetOf n) := equal

def nonpivot (i : Fin n) (x : SetOf n) :=
  (List.finRange n).any fun j => x j && others i j

def triplet (a b : SetOf n) (i : Fin n) (m : Bool) :=
  [encode a b i,center i m,decode a b i]

theorem trial : tick x (center i m) j =
    if j == i && !nonpivot i x then m || !x j else x j := by
  rw [center,read]
  rfl

theorem nonpivot_iff : nonpivot i x = true ↔ ∃ j, x j = true ∧ j ≠ i := by
  simp [nonpivot,others]

theorem hits_zero : tick (fun _ => false) (center i m) = pivot i := by
  funext j
  have h : nonpivot i (fun _ => false) = false := by simp [nonpivot]
  rw [trial,h]
  unfold pivot
  cases j == i <;> cases m <;> rfl

theorem hits_unit : tick (pivot i) (center i m) = if m then pivot i else fun _ => false := by
  funext j
  have h : nonpivot i (pivot i) = false := by
    apply Bool.eq_false_iff.mpr; simp [nonpivot_iff,pivot]
  rw [trial,h]
  cases m <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> unfold pivot <;> cases j == i <;> rfl

theorem far (a : x ≠ fun _ => false) (b : x ≠ pivot i) : nonpivot i x = true := by
  apply Classical.byContradiction
  rw [nonpivot_iff]
  intro k
  by_cases h : x i = true
  · apply b; funext j; unfold pivot; grind
  apply a; funext j; grind

theorem misses (a : x ≠ fun _ => false) (b : x ≠ pivot i) :
    tick x (center i m) = x := by
  funext j
  rw [trial,far a b]
  simp

theorem small_edit (e : a i ≠ b i) (x : SetOf n) (m : Bool) :
    (triplet a b i m).foldl tick x = edit x ⟨a,b,m⟩ := by
  simp only [triplet,List.foldl_cons,List.foldl_nil,edit,swap]
  by_cases u : x = a
  · subst x
    rw [to_zero,hits_zero,←to_unit e,cancel]
    simp
  by_cases v : x = b
  · subst x
    rw [to_unit e,hits_unit]
    cases m
    · simp only [Bool.false_eq_true,↓reduceIte]
      rw [←to_zero (b:=b) (i:=i) (a:=a),cancel]
      simp [u]
    simp only [↓reduceIte]
    rw [←to_unit e,cancel]
    simp [u]
  have one : tick x (encode a b i) ≠ pivot i := by
    rw [←to_unit e]; intro h; apply v
    rw [←cancel (i:=i) (b:=b) (a:=a) (x:=x),h,cancel]
  have zero : tick x (encode a b i) ≠ fun _ => false := by
    rw [←to_zero (a:=a) (b:=b) (i:=i)]; intro h; apply u
    rw [←cancel (a:=a) (b:=b) (i:=i) (x:=x),h,cancel]
  rw [misses zero one,cancel]
  simp [u,v]

def witness (e : Edit (SetOf n)) :=
  (List.finRange n).find? fun i => e.a i != e.b i

def emit (e : Edit (SetOf n)) :=
  match witness e with
  | none => []
  | some i => triplet e.a e.b i e.merge

variable {e : Edit (SetOf n)}

theorem emits : (emit e).foldl tick x = edit x e := by
  rw [emit]
  cases h : witness e with
  | some i =>
    exact small_edit (i:=i) (a:=e.a) (b:=e.b)
      (bne_iff_ne.mp (List.find?_some (p:=fun j => e.a j != e.b j) h)) x e.merge
  | none =>
    have k : e.a = e.b := by
      funext j
      apply Classical.byContradiction
      intro u
      exact (List.find?_eq_none.mp h) j (List.mem_finRange _) (bne_iff_ne.mpr u)
    simp [edit,swap,k]
    grind

theorem bounded (e : Edit (SetOf n)) : (emit e).length ≤ 3 := by
  rw [emit]
  split <;> simp [triplet]

theorem legal (e : Edit (SetOf n)) (u : Update (Fin n)) (h : u ∈ emit e) :
    u.short = false := by
  rw [emit] at h
  split at h
  · contradiction
  simp [triplet] at h
  rcases h with rfl|rfl|rfl <;> rfl

end Pinwheel.Collective.Flow.InPlace
