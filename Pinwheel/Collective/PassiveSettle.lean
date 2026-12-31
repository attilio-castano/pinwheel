import Pinwheel.Collective.PassiveProbe

/-! If even one role stays free, completing all settled roles
leaves the two sensitive switch settings indistinguishable. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}
variable {z y : Panel p q} {a' : Fin q} {b : Bool} {m : Nat}
variable {s r l : Position p q}

def allowance (b : Bool) (t k : Nat) := t + if b then min t k else 0

variable {P : Trial p q → Prop} {tree : Tree p q A}

theorem Position.settled (sensitive : Changes f) (constant : ∀ z, Has s z → f z = v) :
    s.free.length = 0 := by
  cases eq : s.free
  · rfl
  rename_i h tail
  obtain ⟨i,a⟩ := h
  let e : Face p q := fun i => (s.coin i,a)
  let w : Switches p := fun _ => True
  have was : Has s (fill e w) := fun j l _ d => ⟨fun h => h.1,fun g => ⟨g,fun _ => trivial⟩⟩
  have now : Has s (fill e (flip w i)) := by
    intro j l fixed d
    refine ⟨fun h => h.1,fun g => ⟨g,?_⟩⟩
    intro live
    have ne : j ≠ i := by
      intro same
      change l = a at live
      subst j l
      exact fixed (by rw [eq]; exact List.mem_cons_self)
    simp [flip,ne,w]
  exact False.elim (sensitive e w i ((constant _ was).trans (constant _ now).symm))

theorem allowance.miss (b : Bool) (t k : Nat) :
    allowance b t k + 1 ≤ allowance b (t+1) k := by
  cases b <;> simp only [allowance,Bool.false_eq_true,if_false,if_true] <;> omega

theorem allowance.hit (b : Bool) (t k : Nat) (pos : 0 < k) :
    allowance b t (k-1) + (if b then 2 else 1) ≤ allowance b (t+1) k := by
  cases b <;> simp only [allowance,Bool.false_eq_true,if_false,if_true] <;> omega

theorem resolveTree (expense : ∀ u, P u → Expense u b) (sensitive : Changes f)
    (legal : tree.legal P) (go : ∀ z, Has s z → tree.runs z (f z) t k) :
    s.free.length ≤ allowance b t k := by
  induction tree generalizing t k s
  · rename_i answer
    rw [Position.settled (v := answer) sensitive (fun z h => Eq.symm (go z h))]
    exact Nat.zero_le _
  rename_i probe yes no yh nh
  obtain ⟨admit,left,right⟩ := legal
  cases t
  · obtain ⟨z,on⟩ := s.some
    exact False.elim (go z on)
  rename_i t
  rcases expense probe admit s with ⟨r,move,off⟩|⟨r,move,on⟩
  · have next (z) (inR : Has r z) : no.runs z (f z) t k := by
      have miss : ¬probe z := fun h => (off z inR).mp h
      simpa only [Tree.runs,if_neg miss] using go z (move.keep z inR)
    exact Nat.le_trans move.cost (Nat.le_trans (Nat.add_le_add_right (nh right next) 1)
      (allowance.miss b t k))
  have next (z) (inR : Has r z) : 0 < k ∧ yes.runs z (f z) t (k-1) := by
    have hit := (on z inR).mpr trivial
    simpa only [Tree.runs,if_pos hit] using go z (move.keep z inR)
  obtain ⟨z,h⟩ := r.some
  have le := yh left (s := r) (t := t) (k := k-1) (fun a ha => (next a ha).2)
  exact Nat.le_trans move.cost (Nat.le_trans (Nat.add_le_add_right le _)
    (allowance.hit b t k (next z h).1))

theorem settle (expense : ∀ u, P u → Expense u b) (sensitive : Changes f)
    (legal : tree.legal P) (go : ∀ z, tree.runs z (f z) t k) : p*q ≤ allowance b t k := by
  obtain ⟨l,nd,len,_⟩ := (Pairs.fins p).prod (Pairs.fins q)
  rw [←len]
  exact resolveTree (s := ⟨l,nd,fun _ _ => false⟩) expense sensitive legal fun z _ => go z

theorem settleHigh (sensitive : Changes f)
    (legal : tree.legal High) (go : ∀ z, tree.runs z (f z) t k) : p*q ≤ t := by
  simpa [allowance] using settle (b := false) (fun _ h => h.expense _) sensitive legal go

theorem settleBoth (sensitive : Changes f)
    (legal : tree.legal Allowed) (go : ∀ z, tree.runs z (f z) t k) :
    p*q ≤ t+k ∧ p*q ≤ 2*t := by
  have le := settle (b := true) (fun _ h => h.expense) sensitive legal go
  simp [allowance] at le
  omega

end Pinwheel.Collective.Passive
