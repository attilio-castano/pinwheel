import Pinwheel.Collective.FlowDateTerm

/-! At each date the gate can ask for the absence of any input at that date. -/
namespace Pinwheel.Collective.Flow.Date

variable {X : Type} {m n k j : Nat} {v l r : List (X → Nat)}
  {x y z : X} {u w f g : X → Nat} {a b : X → Prop}
  {ok : List (X → Nat) → Prop}

def Shows (m : Nat) (v : List (X → Nat)) (k : Nat) (a : X → Prop) :=
  ∃ f, Term m v f ∧ ∀ x, f x = k ↔ a x

theorem Shows.transport (e : Shows m v k a) (h : ∀ x, a x ↔ b x) :
    Shows m v k b := by
  obtain ⟨g,t,y⟩ := e
  exact ⟨g,t,fun x => (y x).trans (h x)⟩

theorem Shows.later (h : Shows m v j a) (e : j ≤ k) (b : k ≤ m) :
    Shows m v k a := by
  induction e
  · exact h
  rename_i k e ih
  obtain ⟨f,t,y⟩ := ih (by omega)
  refine ⟨test k [f],useTest (by simpa) ?_,fun _ => up.trans (y _)⟩
  simpa using t

theorem Shows.absent (h : Shows m v k a) (e : k+1 ≤ m) :
    Shows m v k (fun x => ¬a x) := by
  obtain ⟨f,t,y⟩ := h
  refine ⟨test k [f],useTest (by simpa) (by simpa using t),?_⟩
  intro x
  simp [question,answers,eq_comm (a:=k),y]

theorem Shows.neither (p : Shows m v k a) (q : Shows m v k b) (e : k+2 ≤ m) :
    Shows m v k (fun x => ¬(a x ∨ b x)) := by
  obtain ⟨f,t,y⟩ := p
  obtain ⟨g,u,z⟩ := q
  refine ⟨test k [f,g],useTest (by simpa) ?_,?_⟩
  · simp [t,u]
  intro x; simp [question,answers,eq_comm (a:=k),y,z]

theorem Shows.both (p : Shows m v k a) (q : Shows m v k b) (e : k+2 ≤ m) :
    Shows m v k (fun x => a x ∧ b x) := by
  apply ((p.absent (by omega)).neither (q.absent (by omega)) e).transport
  intro x; simp

theorem Shows.either (p : Shows m v k a) (q : Shows m v k b) (e : k+2 ≤ m) :
    Shows m v k (fun x => a x ∨ b x) := by
  apply ((p.neither q e).absent (by omega)).transport
  intro x; grind

theorem Shows.fixed (h : ∀ x y, a x ↔ a y) (e : k+2 ≤ m) :
    Shows m v k a := by
  by_cases y : ∃ x, a x
  · obtain ⟨x,b⟩ := y
    exact ⟨atTime k,constant (by omega),fun t => iff_of_true rfl ((h x t).mp b)⟩
  exact ⟨atTime (k+1),constant (by omega),fun t => iff_of_false (by unfold atTime; omega)
    (fun q => y ⟨t,q⟩)⟩

def SameAnswers (s : List (X → Prop)) (x y : X) :=
  ∀ a ∈ s, a x ↔ a y

def piece (s : List (X → Prop)) (a b : X → Prop) (x : X) :=
  ∃ y, a y ∧ b y ∧ SameAnswers s x y

variable {s : List (X → Prop)}

theorem piece.same (e : SameAnswers s x y) :
    piece s a b x → piece s a b y := by
  rintro ⟨z,u,v,h⟩
  exact ⟨z,u,v,fun p m => (e p m).symm.trans (h p m)⟩

theorem piece.iff (e : SameAnswers s x y) :
    piece s a b x ↔ piece s a b y := by
  exact ⟨same e,same (fun g t => (e g t).symm)⟩

theorem parts (e : ∀ x y, SameAnswers (b::s) x y → (a x ↔ a y)) :
    ∀ x, ((b x ∧ piece s a b x) ∨ (¬ b x ∧ piece s a (fun y => ¬ b y) x)) ↔ a x := by
  intro x
  have h : ∀ y, a y → (b x ↔ b y) → SameAnswers s x y → a x := by
    intro y u q z
    apply (e x y _).mpr u
    intro f v
    rcases List.mem_cons.mp v with rfl|w
    · exact q
    exact z _ w
  constructor
  · rintro (⟨t,y,u,v,z⟩|⟨t,y,u,v,z⟩)
    · exact h y u (iff_of_true t v) z
    exact h y u (iff_of_false t v) z
  intro t
  by_cases k : b x
  · exact Or.inl ⟨k,x,t,k,fun _ _ => Iff.rfl⟩
  exact Or.inr ⟨k,x,t,k,fun _ _ => Iff.rfl⟩

theorem boolean (h : ∀ q ∈ s, Shows m v k q)
    (e : ∀ x y, SameAnswers s x y → (a x ↔ a y)) (b : k+2 ≤ m) :
    Shows m v k a := by
  induction s generalizing a
  · exact Shows.fixed (fun x y => e x y (by simp [SameAnswers])) b
  rename_i p s ih
  have u : ∀ g ∈ s, Shows m v k g := fun g y => h _ (List.mem_cons_of_mem _ y)
  have y (q : X → Prop) : Shows m v k (piece s a q) := ih u (fun _ _ m => piece.iff m)
  have z := h p List.mem_cons_self
  exact ((z.both (y p) b).either ((z.absent (by omega)).both (y (fun x => ¬p x)) b) b).transport
    (parts e)

end Pinwheel.Collective.Flow.Date
