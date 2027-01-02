import Pinwheel.Collective.PassiveMark

/-! If a cube avoids banning a whole role, its cuts fit in a
half cube. With no positive requirements, exactly one chosen
representative must be banned. Erasing a designated coin then
leaves enough information to reconstruct it. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q t k : Nat} {a i j : Fin q} {b d : Bool}
variable {c f : Cube q} {x y : Edge q} {v w : Prop}

def Pack (s : Edge q → Prop) (e : Edge q → Coins q) :=
  ∀ ⦃x y⦄, s x → s y → e x = e y → x = y

def Half (s : Edge q → Prop) :=
  ∃ (e : Edge q → Coins q) (a : Fin q) (d : Bool),
    Pack s e ∧ ∀ ⦃x⦄, s x → e x a = d

def erase (a : Fin q) (x : Edge q) : Coins q :=
  fun i => if i = a then false else x.1 i

def Pure (c : Cube q) := ∀ i b, ¬c.pos i b

theorem Pure.banned (h : Pure c) (u : Cut c x) : c.neg x.2 (x.1 x.2) := by
  exact u.spot.resolve_left (h _ _)

theorem Pure.role (h : Pure c) (u : Cut c x) (r : Cut c y)
    (eq : erase a x = erase a y) (ne : x.2 ≠ a) : x.2 = y.2 := by
  have same : x.1 x.2 = y.1 x.2 := by simpa [erase,ne] using congrFun eq x.2
  apply r.ready.only
  rw [←same]
  exact h.banned u

theorem Pure.lock (h : Pure c) (u : Cut c x) (ban : c.neg a b)
    (some : ¬c.whole a) : x.1 a = b ↔ x.2 = a := by
  constructor
  · intro eq
    exact (u.ready.only a (eq.symm ▸ ban)).symm
  intro eq
  have yes := h.banned u
  rw [eq] at yes
  apply Classical.byContradiction
  intro ne
  apply some
  intro d
  have choice : d = x.1 a ∨ d = b := by cases d <;> cases b <;> cases ha : x.1 a <;> simp_all
  rcases choice with rfl|rfl <;> assumption

theorem Pure.pack (h : Pure c) (ban : c.neg a b) (some : ¬c.whole a) :
    Pack (Cut c) (erase a) := by
  intro x y u r eq
  have same : x.2 = y.2 := by
    by_cases i : x.2 = a
    · by_cases j : y.2 = a
      · exact i.trans j.symm
      exact (h.role r u eq.symm j).symm
    exact h.role u r eq i
  refine Prod.ext ?_ same
  funext i
  by_cases ha : i = a
  · subst i
    have iff : x.1 a = b ↔ y.1 a = b := by
      rw [h.lock u ban some,h.lock r ban some,same]
    revert iff
    cases x.1 a <;> cases y.1 a <;> cases b <;> simp
  simpa [erase,ha] using congrFun eq i

theorem half (anchor : Fin q) (simple : ∀ i, ¬c.whole i) : Half (Cut c) := by
  by_cases active : ∃ i b, c.pos i b
  · obtain ⟨i,b,on⟩ := active
    refine ⟨mark c i,i,b,?_,?_⟩
    · intro x y u r eq
      exact mark.exact ⟨u.ready,Or.inl u.spot⟩ ⟨r.ready,Or.inl r.spot⟩ eq
    intro x u
    exact (mark.anchor x c i).trans (u.ready.picks i b on)
  have h : Pure c := fun i b yes => active ⟨i,b,yes⟩
  by_cases off : ∃ i b, c.neg i b
  · obtain ⟨i,b,no⟩ := off
    exact ⟨erase i,i,false,h.pack no (simple _),fun _ _ => if_pos rfl⟩
  have never (x) (yes : Cut c x) : False := off ⟨_,_,h.banned yes⟩
  exact ⟨erase anchor,anchor,false,fun _ _ u => False.elim (never _ u),fun _ _ => if_pos rfl⟩

end Pinwheel.Collective.Passive
