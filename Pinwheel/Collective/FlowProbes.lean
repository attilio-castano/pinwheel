import Pinwheel.Collective.FlowFirstVote

/-! Distinguishing probes at capacity force two different first
listening roles at every nonfinal position. A and B are asymmetric. -/
namespace Pinwheel.Collective.Flow.Rigid

open Duplex
open Horizon (early snapshot Related)

variable {ι ρ : Type} {t j k n : Nat} {c d : Nat → Pair} {D : ρ → Nat → Pair}
  {x y : Pair} {u v w : List Pair} {s r : Phase}

def AOnly (d : Nat → Pair) (j t : Nat) :=
  Starts d j false ∧ ∀ k, j < k → k < t → (d k).left = false

def Late (d : Nat → Pair) (j t : Nat) :=
  Starts d j true ∧
  (∀ k, j < k → k < t → (d k).left = true) ∧
  (∀ k, j < k → k+1 < t → (d k).right = false)

theorem no_A (x : wins d k (List.replicate n A) = false) :
    ∀ j, k ≤ j → j < k+n → (d j).left = false := by
  induction n generalizing k
  · intro j a b; omega
  rename_i n ih
  rw [List.replicate_succ,wins] at x
  simp [A] at x
  intro j l u
  by_cases h : j = k
  · exact h.symm ▸ x.1
  exact ih x.2 j (by omega) (by omega)

theorem Full.early_site (h : Full t c D) (e : j < t) : ∃ i, AOnly (D i) j t := by
  let u := List.replicate (t-(j+1)) A
  have k (x : Pair) : j+(x::u).length = t := by simp [u]; omega
  have diff : snapshot (A::u) ≠ snapshot (empty::u) := by
    intro m
    have z := (Horizon.decompose m).2.1
    contradiction
  obtain ⟨i,w,a⟩ := h.detect (k _) (k _) diff
  simp [wins,A,empty] at a
  have z : (D i j).left = true ∧ wins (D i) (j+1) u = false := by grind
  refine ⟨i,⟨w,z.1⟩,?_⟩
  intro r l b
  exact no_A z.2 r l (by omega)

theorem Full.late_site (h : Full t c D) (l : j+1+u.length = t) (e : snapshot u ≠ none) :
    ∃ i, Starts (D i) j true ∧ wins (D i) (j+1) u = true := by
  have diff : snapshot (A::u) ≠ snapshot (both::u) := by
    intro m
    have z := (Horizon.decompose m).2.2 e
    contradiction
  have k (x : Pair) : j+(x::u).length = t := by simp; omega
  obtain ⟨i,w,a⟩ := h.detect (k _) (k _) diff
  rw [wins,wins] at a
  refine ⟨i,⟨w,?_⟩,?_⟩
  · change D i j = B
    rcases r : D i j with ⟨a',b'⟩
    cases a' <;> cases b' <;> simp_all [A,B,both]
  cases r : wins (D i) (j+1) u <;> simp_all [A,both]

theorem dark_prefix : wins d k (dark n ++ u) = wins d (k+n) u := by
  induction n generalizing k
  · rfl
  rename_i n ih
  rw [dark,List.replicate_succ,List.cons_append,wins]
  change wins d (k+1) (dark n ++ u) = _
  rw [ih]
  rw [show k+1+n = k+(n+1) by omega]

theorem dark_loses : wins d k (dark n) = false := by
  simpa [wins] using (dark_prefix (k:=k) (n:=n) (u:=[]) (d:=d))

theorem lost_B (h : wins d k (List.replicate n B ++ [A]) = true) :
    ∀ j, k ≤ j → j < k+n → (d j).right = false := by
  induction n generalizing k
  · intro j a b; omega
  rename_i n ih
  rw [List.replicate_succ,List.cons_append,wins] at h
  simp [B] at h
  intro j l u
  by_cases e : j = k
  · exact e.symm ▸ h.1
  exact ih h.2 j (by omega) (by omega)

theorem Full.late_horizon (h : Full t c D) (e : j+1 < t) :
    ∃ i, Starts (D i) j true ∧ ∀ k, j < k → k+1 < t → (D i k).right = false := by
  let u := List.replicate (t-(j+2)) B ++ [A]
  have m : j+1+u.length = t := by simp [u]; omega
  have z : snapshot u ≠ none := by simp [u,Horizon.extendsAt,snapshot,A]
  obtain ⟨i,r,a⟩ := h.late_site m z
  exact ⟨i,r,fun k l b => lost_B a k l (by omega)⟩

theorem Full.late_hears (h : Full t c D) (l : j < k) (b : k < t) :
    ∃ i, Starts (D i) j true ∧ (D i k).left = true := by
  let u := dark (k-(j+1)) ++ A::dark (t-(k+1))
  have m : j+1+u.length = t := by simp [u,dark]; omega
  have z : snapshot u ≠ none := by simp [u,dark,Horizon.extendsAt,snapshot,A,Horizon.zeros]
  obtain ⟨i,r,a⟩ := h.late_site m z
  rw [dark_prefix,wins,dark_loses,show j+1+(k-(j+1)) = k by omega] at a
  exact ⟨i,r,by simpa [A] using a⟩

end Pinwheel.Collective.Flow.Rigid
