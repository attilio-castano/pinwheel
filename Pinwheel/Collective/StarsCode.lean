import Pinwheel.Collective.StarsFees

/-! Generate invitations. Each listener knows just its own name. Send at most
one high per gate for a singleton, including no high in every wildcard row. -/
namespace Pinwheel.Collective.Stars

variable {n u a d : Nat} {w : List Nat} {x y : Name} {l : Family}
  {v i j : Fin n} {value : Int → Nat}
  {r : Row n} {rs : List (Row n)} {f : Fin n → Name} {k : Int}

theorem demand_size {cs : List Bool} (h : demand u a = some cs) : u = cs.length := by
  unfold demand at h
  split at h
  · contradiction
  rw [←Option.some.inj h]
  exact length_lights.symm

def row (u : Nat) (g : Fin n → Nat) : Row n where
  width := u
  test := fun i => demand u (g i)
  send := fun i => signal u (g i)
  size := fun _ _ h => demand_size h
  fit := fun _ => length_lights

def code : List Nat → (Fin n → Name) → List (Row n)
  | [],_ => []
  | u::w,f => row u (fun i => (f i).headD 0) :: code w (fun i => (f i).tail)

def Fits (w : List Nat) (f : Fin n → Name) := ∀ i, possible w (f i)

def Labels (w : List Nat) (k : Int) (f : Fin n → Name) :=
  Fits w f ∧ (∀ i, rank (f i) = k) ∧ (∀ i j, f i = f j → i = j)

theorem Fits.tail (h : Fits (u::w) f) : Fits w (fun i => (f i).tail) := by
  intro i
  have p := h i
  cases e : f i <;> simp_all [possible]

theorem Fits.head (h : Fits (u::w) f) : (f i).headD 0 ≤ u := by
  have p := h i
  cases e : f i <;> simp_all [possible]

theorem Fits.empty (h : Fits [] f) (i : Fin n) : f i = [] := by
  have p := h i
  cases e : f i <;> simp_all [possible]

theorem Fits.nonempty (h : Fits (u::w) f) (i : Fin n) : (f i).headD 0 :: (f i).tail = f i := by
  have p := h i
  cases e : f i <;> simp_all [possible]

theorem Fits.heard (h : Fits w f) : heard (code w f) i j ↔ below (f i) (f j) := by
  induction w generalizing f
  · simp [code,h.empty,below,Stars.heard]
  rename_i u w ih
  rw [code,heard_cons,ih h.tail]
  simp only [row,choose_letter h.head]
  conv => rhs; rw [←h.nonempty i,←h.nonempty j,below]

theorem Fits.isolate (h : Fits w f) (s : Separated f) : Isolates (code w f) := by
  intro i j
  rw [h.heard]
  exact ⟨s i j,fun e => by rw [e]; exact refl _⟩

theorem widths_code : widths (code w f) = w := by
  induction w generalizing f
  · rfl
  rename_i u w ih
  rw [code,widths,List.map_cons]
  exact congrArg (List.cons u) (ih (f:=fun i => (f i).tail))

theorem Labels.unique (h : Labels w k f) : Separated f := by
  intro i j e
  exact h.2.2 _ _ ((weight e).2 ((h.2.1 i).trans (h.2.1 j).symm))

theorem Labels.isolate (h : Labels w k f) : Isolates (code w f) := by
  exact h.1.isolate h.unique

theorem Fits.price (h : Fits w f) : fee (code w f) i = rank (f i) := by
  induction w generalizing f
  · rw [h.empty,rank]; rfl
  rename_i u w ih
  have y := ih h.tail
  rw [code]
  conv => rhs; rw [←h.nonempty i,rank]
  simp only [fee,row,demand,List.filter_cons] at y ⊢
  split <;> simp_all

end Pinwheel.Collective.Stars
