import Pinwheel.Collective.FlowRenew

/-! Once an early or late vote catches a receiver, its direct bit
is settled. The full-capacity decoder is a time-ordered decision list. -/
namespace Pinwheel.Collective.Flow.Rigid

open Duplex
open Horizon (early snapshot Related)

variable {ι ρ : Type} {t j k n : Nat} {c d : Nat → Pair} {D : ρ → Nat → Pair}
  {x y : Pair} {u v w : List Pair} {s r : Phase}

def wins (d : Nat → Pair) : Nat → List Pair → Bool
  | _, [] => false
  | k, x::xs => (x.left && (d k).left) ||
      (!(x.right && (d k).right) && wins d (k+1) xs)

theorem early_wins (h : KeepA t c) (a : early s = true)
    (e : 0 < k) (b : k+u.length ≤ t) : early (run c d k s u) = true := by
  induction u generalizing k s
  · exact a
  rename_i x u ih
  rw [List.length_cons] at b
  rw [run]
  apply ih _ (by omega) (by omega)
  rw [Horizon.bit,a,h k e (by omega)]
  cases x.left <;> rfl

theorem late_wins (h : KeepB t c) (a : hold s = .late)
    (e : 0 < k) (b : k+u.length ≤ t) : early (run c d k s u) = false := by
  induction u generalizing k s
  · cases s <;> simp_all [hold,early,run]
  rename_i x u ih
  rw [List.length_cons] at b
  rw [run]
  by_cases z : u = []
  · subst u
    rw [run,Horizon.bit]
    cases s <;> simp_all [hold,early]
  have y : u.length ≠ 0 := by simpa using z
  apply ih _ (by omega) (by omega)
  have keep := h k e (by omega)
  cases s <;> cases q : x.right <;> simp_all [update,hold]

theorem scan (a : KeepA t c) (b : KeepB t c) (m : k+u.length ≤ t) :
    early (run c d k .live u) = wins d k u := by
  induction u generalizing k
  · rfl
  rename_i x u ih
  rw [List.length_cons] at m
  rw [run,wins,update]
  cases p : (x.left && (d k).left)
  · cases q : (x.right && (d k).right)
    · exact ih (by omega)
    exact late_wins b (s:=.b6) rfl (by omega) (by omega)
  exact early_wins a (s:=.a4) rfl (by omega) (by omega)

theorem Full.scan (h : Full t c D) (l : u.length = t) : bit c d u = wins d 0 u := by
  exact Rigid.scan h.keepA h.keepB (by omega)

def Blank (d : Nat → Pair) (k n : Nat) := ∀ j, k ≤ j → j < k+n → d j = empty

def Starts (d : Nat → Pair) (j : Nat) (b : Bool) :=
  Blank d 0 j ∧ (if b then d j = B else (d j).left = true)

theorem start_test
    (h : wins d k (List.replicate n both ++ u) ≠ wins d k (List.replicate n both ++ v)) :
    Blank d k n ∧ wins d (k+n) u ≠ wins d (k+n) v := by
  induction n generalizing k
  · exact ⟨fun j _ _ => by omega,h⟩
  rename_i n ih
  rw [List.replicate_succ,List.cons_append,List.cons_append,wins,wins] at h
  have z : d k = empty := by
    rcases e : d k with ⟨a,b⟩
    cases a <;> cases b <;> simp_all [both,empty]
  simp [z,both,empty] at h
  obtain ⟨b,r⟩ := ih h
  refine ⟨?_,?_⟩
  · intro j l m
    by_cases y : j = k
    · rwa [y]
    exact b j (by omega) (by omega)
  rwa [show k+(n+1) = k+1+n by omega]

theorem cancel (e : snapshot (w ++ u) = snapshot (w ++ v)) :
    snapshot u = snapshot v := by
  induction w
  · exact e
  rename_i x w ih
  exact ih (Horizon.decompose e).1

theorem Full.detect (h : Full t c D) (m : j+u.length = t) (n : j+v.length = t)
    (diff : snapshot u ≠ snapshot v) :
    ∃ i, Blank (D i) 0 j ∧ wins (D i) j u ≠ wins (D i) j v := by
  let z := List.replicate j both
  have l : (z ++ u).length = t := by simp [z,m]
  have r : (z ++ v).length = t := by simp [z,n]
  obtain ⟨i,k⟩ := h.test _ _ l r (fun eq => diff (cancel eq))
  rw [h.scan l,h.scan r] at k
  have e := start_test k
  rw [Nat.zero_add] at e
  exact ⟨i,e⟩

end Pinwheel.Collective.Flow.Rigid
