import Pinwheel.Collective.FlowBinary

/-! Two ways to join independent request populations. Only the second
population is conditional. All surviving jobs keep their own grants. -/
namespace Pinwheel.Collective.Flow.Choice

open Screen
variable {α β γ : Type} {a : Bool} {x x' : Mask α} {y y' : Mask β}

structure Rule (α : Type) where
  jobs : List α
  full : Covers jobs
  occupied : jobs ≠ []
  select : Mask α → Mask α
  sound : ∀ {x i}, select x i = true → x i = true
  keeps : ∀ x, jobs.any (select x) = jobs.any x

variable {P : Rule α} {Q : Rule β}

def block (g : List α) (c : Covers g) (d : g ≠ []) : Rule α :=
  ⟨g,c,d,id,fun h => h,fun _ => rfl⟩

def group (P : Rule α) (Q : Rule β) := P.jobs.map Sum.inl ++ Q.jobs.map Sum.inr

def output (a : Bool) (P : Rule α) (Q : Rule β) (z : Mask (α ⊕ β)) :=
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  Sum.elim (P.select x) (if a && P.jobs.any x then nobody else Q.select y)

theorem Rule.empty (P : Rule α) : P.select nobody = nobody := by
  funext i
  cases h : P.select nobody i
  · rfl
  have := P.sound h; contradiction

theorem Rule.win (h : P.jobs.any x = true) : ∃ i, x i = true ∧ P.select x i = true := by
  rw [←P.keeps] at h
  obtain ⟨i,_,r⟩ := List.any_eq_true.mp h
  exact ⟨i,P.sound r,r⟩

theorem Rule.all (P : Rule α) : P.jobs.any everybody = true := by
  obtain ⟨i,h⟩ := List.exists_mem_of_ne_nil _ P.occupied
  exact List.any_eq_true.mpr ⟨i,h,rfl⟩

theorem group_full : Covers (group P Q) := by
  rintro (i|j) <;> simp [group,P.full _,Q.full _]

theorem group_any {z : Mask (α ⊕ β)} :
    (group P Q).any z = (P.jobs.any (z ∘ Sum.inl) || Q.jobs.any (z ∘ Sum.inr)) := by
  simp [group,List.any_map]

theorem out {z : Mask (α ⊕ β)} {i : α ⊕ β} (p : output a P Q z i = true) : z i = true := by
  cases i
  · exact P.sound p
  rename_i j
  unfold output at p
  simp only [Sum.elim_inr] at p
  split at p
  · contradiction
  exact Q.sound p

theorem preserves (z : Mask (α ⊕ β)) : (group P Q).any (output a P Q z) = (group P Q).any z := by
  rw [group_any,group_any]
  change (P.jobs.any (P.select (z ∘ Sum.inl)) || Q.jobs.any (if _ then _ else _)) = _
  rw [P.keeps]
  cases a <;> cases P.jobs.any (z ∘ Sum.inl) <;> simp [Q.keeps]

theorem occupied : group P Q ≠ [] := by
  simp [group,P.occupied]

def join (a : Bool) (P : Rule α) (Q : Rule β) : Rule (α ⊕ β) :=
  ⟨group P Q,group_full,occupied,output a P Q,fun h => out h,preserves⟩

abbrev both := @join α β false

abbrev prefer := @join α β true

def Local (P : Rule α) (extra : Bool) (x y : Mask α) :=
  (∀ i, x i = y i → P.select x i = P.select y i) ∧
  (extra = true → P.jobs.any x = P.jobs.any y)

def Informs (P : Rule α) (extra : Bool) (send : Mask α → γ) :=
  ∀ ⦃x y⦄, send x = send y → Local P extra x y

variable {extra : Bool}

theorem active :
    (join a P Q).jobs.any (Sum.elim x y) = (P.jobs.any x || Q.jobs.any y) := by
  exact group_any

theorem left {i : α} :
    (join a P Q).select (Sum.elim x y) (.inl i) = P.select x i := by
  rfl

theorem right {j : β} :
    (join a P Q).select (Sum.elim x y) (.inr j) =
      if a && P.jobs.any x then false else Q.select y j := by
  change (if a && P.jobs.any x then nobody else Q.select y) j = _
  split <;> rfl

theorem Local.second
    (h : Local (join a P Q) extra (Sum.elim nobody y) (Sum.elim nobody y')) :
    Local Q extra y y' := by
  constructor
  · intro j e
    have d := h.1 (.inr j) e
    simpa [right,nobody] using d
  intro e
  have z : P.jobs.any nobody = false := by simp [nobody]
  simpa only [active,z,Bool.false_or] using h.2 e

theorem Local.first
    (h : Local (join a P Q) extra (Sum.elim x y) (Sum.elim x' y))
    (u : extra = false → Q.jobs.any y = true) :
    Local P a x x' := by
  refine ⟨fun i l => h.1 (.inl i) l,?_⟩
  intro m
  cases d : Q.jobs.any y
  · have t : extra = true := by grind
    simpa only [active,d,Bool.or_false] using h.2 t
  obtain ⟨j,_,e⟩ := Rule.win d
  have p := h.1 (.inr j) rfl
  apply Bool.eq_iff_iff.mpr
  simpa [right,m,e] using p

theorem Local.together
    (c : Local P a x x') (d : Local Q false y y') :
    Local (join a P Q) false (Sum.elim x y) (Sum.elim x' y') := by
  refine ⟨?_,by simp⟩
  rintro (i|j) h
  · exact c.1 i h
  rw [right,right,d.1 j h]
  cases a
  · rfl
  rw [c.2 rfl]

theorem split (z : Mask (α ⊕ β)) :
    Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
  funext i
  cases i <;> rfl

end Pinwheel.Collective.Flow.Choice
