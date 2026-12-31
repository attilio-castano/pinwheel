import Pinwheel.Collective.PassiveBox

/-! Adaptive tests. Budget elapsed tests and positive answers on each
actual input. Unreachable branches need not respect either limit.
A path predicate contains only the positive tests seen so far. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}
variable {E : Type} {sampleAt : E → Switches p → Panel p q}
variable {live : E → Fin p → Prop} {b : Trial p q}

inductive Tree (p q : Nat) (A : Type) where
  | stop (a : A)
  | ask (u : Trial p q) (yes no : Tree p q A)

def Tree.legal (P : Trial p q → Prop) : Tree p q A → Prop
  | .stop _ => True
  | .ask u y n => P u ∧ y.legal P ∧ n.legal P

def Tree.runs (z : Panel p q) (a : A) : Tree p q A → Nat → Nat → Prop
  | .stop b, _, _ => b = a
  | .ask .., 0, _ => False
  | .ask u y n, t+1, k =>
    if u z then 0 < k ∧ y.runs z a t (k-1) else n.runs z a t k

def Matches (sampleAt : E → Switches p → Panel p q) (f : Panel p q → A)
    (u : Trial p q) (r : Tree p q A) (t k : Nat) (e : E) :=
  (∃ w, u (sampleAt e w)) ∧
  ∀ w, u (sampleAt e w) → r.runs (sampleAt e w) (f (sampleAt e w)) t k

def Isolates (sampleAt : E → Switches p → Panel p q) (live : E → Fin p → Prop)
    (u : Trial p q) (e : E) :=
  ∃ w, u (sampleAt e w) ∧ ∀ i, live e i → ¬u (sampleAt e (flip w i))

def quota (charge : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, j => charge j
  | t+1, 0, j => quota charge t 0 j
  | t+1, k+1, j => quota charge t k (j+1) + quota charge t (k+1) j

variable {y r : Tree p q A} {x : E} {charge : Nat → Nat} {m : Nat}

theorem quota.self (charge : Nat → Nat) (t k m : Nat) : charge m ≤ quota charge t k m := by
  induction t
  · exact Nat.le_refl _
  rename_i t ih
  cases k
  · exact ih
  exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem Matches.stop (ok : Matches sampleAt f u (.stop v) t k x)
    (varies : ∀ e w i, live e i → f (sampleAt e w) ≠ f (sampleAt e (flip w i))) :
    Isolates sampleAt live u x := by
  obtain ⟨⟨w,on⟩,all⟩ := ok
  refine ⟨w,on,?_⟩
  intro i yes hit
  have a : v = f (sampleAt x w) := all w on
  exact varies x w i yes (a.symm.trans (all _ hit))

theorem Matches.zero (ok : Matches sampleAt f u (.ask b y r) 0 k x) : False := by
  obtain ⟨⟨w,on⟩,all⟩ := ok
  exact all w on

theorem Matches.miss (ok : Matches sampleAt f u (.ask b y r) (t+1) k x)
    (never : ¬∃ w, u (sampleAt x w) ∧ b (sampleAt x w)) : Matches sampleAt f u r t k x := by
  refine ⟨ok.1,?_⟩
  intro w on
  have no : ¬b (sampleAt x w) := fun hit => never ⟨w,on,hit⟩
  simpa only [Tree.runs,if_neg no] using ok.2 w on

theorem Matches.hit (ok : Matches sampleAt f u (.ask b y r) (t+1) k x)
    (some : ∃ w, u (sampleAt x w) ∧ b (sampleAt x w)) :
    0 < k ∧ Matches sampleAt f (fun z => u z ∧ b z) y t (k-1) x := by
  have step (w) (on : u (sampleAt x w)) (yes : b (sampleAt x w)) :
        0 < k ∧ y.runs (sampleAt x w) (f (sampleAt x w)) t (k-1) := by
    simpa only [Tree.runs,if_pos yes] using ok.2 w on
  refine ⟨?_,some,fun w h => (step w h.1 h.2).2⟩
  obtain ⟨w,h,g⟩ := some
  exact (step w h g).1

end Pinwheel.Collective.Passive
