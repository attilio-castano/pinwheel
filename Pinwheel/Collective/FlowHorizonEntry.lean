import Pinwheel.Collective.FlowHorizonCount

/-! Decode the snapshot in parallel. A mark remembers an A.
A data site goes on A hold exactly when B was absent
there and some later A has committed it. -/
namespace Pinwheel.Collective.Flow.Horizon

open Duplex
variable {x y : Pair} {xs ys zs : List Pair} {n i j t : Nat} {p q : Option (List Pair)}

def entry : Option (List Pair) → Nat → Pair
  | none, _ => empty
  | some [], 0 => ⟨true,false⟩
  | some [], _+1 => empty
  | some (x::_), 0 => ⟨x.left,!x.right⟩
  | some (_::xs), i+1 => entry (some xs) i

def anyA (xs : List Pair) := xs.any Pair.left

theorem anyA_eq : anyA xs = (snapshot xs).isSome := by
  induction xs
  · rfl
  rename_i x xs ih
  rw [snapshot]
  simp only [anyA,List.any_cons] at ih ⊢
  rw [ih]
  cases snapshot xs <;> cases x.left <;> rfl

theorem here : entry (snapshot (x::xs)) 0 = ⟨x.left,!x.right && anyA xs⟩ := by
  rw [snapshot,anyA_eq]
  rcases x with ⟨a,b⟩
  cases snapshot xs <;> cases a <;> cases b <;> rfl

theorem later : entry (snapshot (x::xs)) (i+1) = entry (snapshot xs) i := by
  rw [snapshot]
  cases snapshot xs <;> cases x.left <;> simp [entry]

theorem last (xs : List Pair) : entry (some xs) xs.length = ⟨true,false⟩ := by
  induction xs
  · rfl
  rename_i x xs ih
  rw [List.length_cons,entry,ih]

theorem past (h : xs.length < i) : entry (some xs) i = empty := by
  induction xs generalizing i
  · cases i
    · simp at h
    rfl
  rename_i x xs ih
  cases i
  · simp at h
  rw [entry]
  apply ih
  simpa using h

theorem boundary (a : p ∈ alphabet t) (r : t ≤ i) : entry p i = empty := by
  cases p
  · simp [entry]
  exact past (Nat.lt_of_lt_of_le (available.mp a) r)

theorem no_last_data (a : p ∈ alphabet t) (r : t ≤ i+1) : (entry p i).right = false := by
  cases p
  · simp [entry,empty]
  rename_i xs
  have e := available.mp a
  by_cases h : xs.length = i
  · rw [←h,last]
  rw [past (by omega : xs.length < i)]
  rfl

theorem same_size (e : entry (some xs) = entry (some ys)) : xs.length = ys.length := by
  by_cases k : ys.length < xs.length
  · have p := congrFun e xs.length
    rw [last,past k] at p
    contradiction
  by_cases h : xs.length < ys.length
  · have p := congrFun e ys.length
    rw [last,past h] at p
    contradiction
  omega

theorem same_word (e : entry (some xs) = entry (some ys)) : xs = ys := by
  have h := same_size e
  induction xs generalizing ys
  · exact (List.length_eq_zero_iff.mp h.symm).symm
  rename_i x xs ih
  cases ys
  · simp at h
  rename_i y ys
  have k := congrFun e 0
  have z : x = y := by
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    simpa [entry] using k
  have p : entry (some xs) = entry (some ys) := by
    funext j
    simpa only [entry] using congrFun e (j+1)
  rw [z,ih p (by simpa using h)]

theorem decode (e : entry p = entry q) : p = q := by
  cases p <;> cases q
  · rfl
  · rename_i ys
    have a := congrFun e ys.length
    rw [last,entry] at a
    contradiction
  · rename_i xs
    have a := congrFun e xs.length
    rw [last,entry] at a
    contradiction
  exact congrArg some (same_word e)

abbrev Address (t : Nat) := Fin t ⊕ Fin (t-1)

def reading (t : Nat) (p : Option (List Pair)) : Address t → Bool :=
  Sum.elim (fun i => !(entry p i.val).left) (fun i => !(entry p i.val).right)

def transmit (t : Nat) : Option (List Pair) → List Pair
  | none => List.replicate t empty
  | some l => l ++ [⟨true,false⟩] ++ List.replicate (t-(l.length+1)) empty

theorem separate (a : p ∈ alphabet t) (b : q ∈ alphabet t)
    (e : reading t p = reading t q) : p = q := by
  apply decode
  funext i
  by_cases h : i < t
  · have u := congrFun e (.inl ⟨i,h⟩)
    have l : (entry p i).left = (entry q i).left := by simpa [reading] using u
    have r : (entry p i).right = (entry q i).right := by
      by_cases m : i < t-1
      · simpa [reading] using congrFun e (.inr ⟨i,m⟩)
      rw [no_last_data a (by omega),no_last_data b (by omega)]
    change Pair.mk (entry p i).left (entry p i).right = _
    rw [l,r]
  rw [boundary a (by omega),boundary b (by omega)]

theorem duration (a : p ∈ alphabet t) : (transmit t p).length = t := by
  cases p
  · simp [transmit]
  have h := available.mp a
  simp [transmit]
  omega

theorem zeros (t : Nat) : snapshot (List.replicate t empty) = none := by
  induction t
  · rfl
  rename_i t ih
  rw [List.replicate_succ,snapshot,ih]
  rfl

theorem represents (t : Nat) (p : Option (List Pair)) : snapshot (transmit t p) = p := by
  cases p
  · exact zeros t
  rw [transmit,extendsAt,zeros]
  simp [extendsAt,snapshot]

end Pinwheel.Collective.Flow.Horizon
