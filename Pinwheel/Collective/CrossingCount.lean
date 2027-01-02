import Pinwheel.Collective.CrossingEnum

/-! Bound how many private tables can lose a row or column. Refill an
empty row arbitrarily to inject the bad family times all row masks. -/
namespace Pinwheel.Collective.Crossing

open Conversation
open Classical

variable {X : Type} {m n p q d : Nat} {fs : List (X → Bool)}

variable {A B : Type} {u : List A} {v : List B}

def Few (p : A → Prop) (n : Nat) :=
  ∃ l : List A, l.length ≤ n ∧ ∀ x, p x → x ∈ l

variable {r s : A → Prop}

theorem Few.add (a : Few r m) (b : Few s n) : Few (fun x => r x ∨ s x) (m+n) := by
  obtain ⟨l,size,left⟩ := a; obtain ⟨h,len,right⟩ := b
  refine ⟨l++h, by rw [List.length_append]; omega,?_⟩
  intro x yes; rw [List.mem_append]; exact Or.imp (left x) (right x) yes

theorem Few.imp (a : Few r m) (f : ∀ x, s x → r x) : Few s m := by
  obtain ⟨u,len,all⟩ := a; exact ⟨u,len, fun x h => all x (f x h)⟩

theorem Few.any (bad : Fin n → A → Prop) (each : ∀ i, Few (bad i) m) :
    Few (fun x => ∃ i, bad i x) (n*m) := by
  suffices ∀ l : List (Fin n), Few (fun x => ∃ i ∈ l, bad i x) (l.length*m) by
    simpa using this (List.finRange n)
  intro l; induction l
  · exact ⟨[],Nat.zero_le _,by simp⟩
  rename_i i l ih; rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
  apply ((each i).add ih).imp; simp

theorem Whole.bound (all : Whole A m) {f : B → A} {w : List B}
    (short : w.Nodup) (inj : ∀ a ∈ w, ∀ b ∈ w, f a = f b → a = b) :
    w.length ≤ m := by
  obtain ⟨l,_,rfl,full⟩ := all
  simpa using (image short inj).length_le_of_subset (l₂ := l) (fun {x} _ => full x)

def refill (i : Fin n) (z : Table m n × Set m) : Table m n :=
  fun k => if i = k then z.2 else z.1 k

theorem refill.inj {i : Fin n} {x y : Table m n × Set m}
    (a : ¬ target x.1 i) (b : ¬ target y.1 i)
    (same : refill i x = refill i y) : x = y := by
  apply Prod.ext
  · funext k; by_cases h : i = k
    · subst k; funext j; exact propext ⟨fun e => False.elim (a ⟨j,e⟩),fun e => False.elim (b ⟨j,e⟩)⟩
    simpa [refill,h] using congrFun same k
  simpa [refill] using congrFun same i

theorem missing (m : Nat) (i : Fin n) :
    Few (fun r : Table m n => ¬ target r i) (2^(m*n)/2^m) := by
  obtain ⟨l,uniq,_,all⟩ := Whole.tables m n
  obtain ⟨v,distinct,sz,_⟩ := Whole.masks m
  let bad := l.filter fun r => decide (¬ target r i)
  have good : bad.Nodup := uniq.sublist List.filter_sublist
  have empty : ∀ x ∈ grid bad v, ¬target x.1 i := by
    rintro ⟨r,w⟩ mem; have := (grid.mem.mp mem).1; simpa [bad,all] using this
  have bound := (Whole.tables m n).bound (f := refill i) (grid.unique good distinct)
    (fun _ a _ b => refill.inj (empty _ a) (empty _ b))
  rw [grid.length,sz] at bound
  exact ⟨bad,(Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr bound, by simp [bad,all]⟩

theorem missingSource (n : Nat) (j : Fin m) :
    Few (fun r : Table m n => ¬ source r j) (2^(m*n)/2^n) := by
  rw [Nat.mul_comm]; obtain ⟨l,len,all⟩ := missing n j
  let flip := fun r : Table n m => fun i k => r k i
  refine ⟨l.map flip,by rwa [List.length_map],?_⟩
  intro r bad; exact List.mem_map.mpr ⟨(fun i k => r k i),all _ bad,rfl⟩

def Many (p : A → Prop) (n : Nat) :=
  ∃ l : List A, l.Nodup ∧ n ≤ l.length ∧ ∀ x ∈ l, p x

def Dense (r : Table m n) :=
  (∀ i, target r i) ∧ (∀ j, source r j)

def safe (m n : Nat) :=
  2^(m*n)-(n*(2^(m*n)/2^m)+m*(2^(m*n)/2^n))

theorem Few.exclude (all : Whole A n) (bad : Few (fun x => ¬r x) m) :
    Many r (n-m) := by
  obtain ⟨l,uniq,size,full⟩ := all; obtain ⟨w,le,others⟩ := bad
  let rest := l.filter fun x => decide (r x)
  have ok : l ⊆ rest++w := by
    intro x mem; by_cases good : r x
    · exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨mem,decide_eq_true good⟩))
    exact List.mem_append.mpr (Or.inr (others x good))
  have h := uniq.length_le_of_subset ok; rw [List.length_append] at h
  exact ⟨rest,uniq.sublist List.filter_sublist,by omega,by simp [rest]⟩

theorem plenty (m n : Nat) : Many (Dense (m := m) (n := n)) (safe m n) := by
  apply Few.exclude (Whole.tables m n)
  have rows := Few.any (fun i => fun r : Table m n => ¬target r i) (missing m)
  have cols := Few.any (fun j => fun r : Table m n => ¬source r j) (missingSource n)
  apply (rows.add cols).imp; intro r bad
  by_cases all : ∀ i, target r i
  · exact Or.inr (Classical.not_forall.mp (fun f => bad ⟨all,f⟩))
  exact Or.inl (Classical.not_forall.mp all)

end Pinwheel.Collective.Crossing
