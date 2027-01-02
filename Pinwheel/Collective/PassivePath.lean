import Pinwheel.Collective.PassiveTree

/-! Choose the first surviving path with hits ordered before misses.
A miss imposes no new condition on that restriction. Each surviving
leaf costs only the charge for its accumulated hits. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}
variable {E : Type} {sampleAt : E → Switches p → Panel p q}
variable {live : E → Fin p → Prop} {b : Trial p q}
variable {y r : Tree p q A} {x : E} {charge : Nat → Nat} {m d : Nat}
variable {P : Trial p q → Prop} {Path : Nat → Trial p q → Prop}

theorem paths
    (vary : ∀ e w i, live e i → f (sampleAt e w) ≠ f (sampleAt e (flip w i)))
    (step : ∀ d u b, Path d u → P b → Path (d+1) (fun z => u z ∧ b z))
    (cost : ∀ d u, Path d u → Few (Isolates sampleAt live u) (charge d*m))
    (legal : r.legal P) (past : Path d u) :
    Few (Matches sampleAt f u r t k) (quota charge t k d*m) := by
  induction r generalizing t k d u
  · obtain ⟨l,size,all⟩ := cost d u past
    exact ⟨l,Nat.le_trans size (Nat.mul_le_mul_right _ (quota.self _ _ _ _)),
      fun x ok => all x (ok.stop vary)⟩
  rename_i b yes no ih hit
  obtain ⟨test,left,right⟩ := legal
  cases t
  · exact ⟨[],Nat.zero_le _,fun _ ok => False.elim ok.zero⟩
  rename_i t
  cases k
  · rw [quota]
    apply (hit right past (t := t) (k := 0)).imp
    intro e ok
    exact ok.miss (fun possible => Nat.lt_irrefl _ (ok.hit possible).1)
  rename_i k
  rw [quota,Nat.add_mul]
  apply ((ih left (step d u b past test) (t := t) (k := k)).add
    (hit right past (t := t) (k := k+1))).imp
  intro e ok
  by_cases possible : ∃ w, u (sampleAt e w) ∧ b (sampleAt e w)
  · exact Or.inl (ok.hit possible).2
  exact Or.inr (ok.miss possible)

theorem limit {n : Nat}
    (space : Whole E (m*n)) (pos : 0 < m)
    (vary : ∀ e w i, live e i → f (sampleAt e w) ≠ f (sampleAt e (flip w i)))
    (zero : Path 0 (fun _ => True))
    (step : ∀ d u b, Path d u → P b → Path (d+1) (fun z => u z ∧ b z))
    (cost : ∀ d u, Path d u → Few (Isolates sampleAt live u) (charge d*m))
    (legal : r.legal P) (ok : ∀ z, r.runs z (f z) t k) : n ≤ quota charge t k 0 := by
  have bound := paths (t := t) (k := k) vary step cost legal zero
  have rich := Pairs.distinct (p := fun _ => True) space id (fun _ => trivial) (fun _ _ h => h)
  have le := Pairs.capacity rich (bound.imp fun _ _ => ⟨⟨fun _ => True,trivial⟩,fun _ _ => ok _⟩)
  rw [Nat.mul_comm] at le
  exact Nat.le_of_mul_le_mul_right le pos

end Pinwheel.Collective.Passive
