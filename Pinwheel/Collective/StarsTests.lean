import Pinwheel.Collective.StarsSignals

/-! A fixed test at each listener, and one publication per desired singleton.
Tests may require any of several bits, even all the bits as alternatives. -/
namespace Pinwheel.Collective.Stars

variable {n u a d : Nat} {w : List Nat} {x y : Name} {l : Family}
  {v i j : Fin n} {value : Int → Nat}

structure Row (n : Nat) where
  width : Nat
  test : Fin n → Option (List Bool)
  send : Fin n → List Bool
  size : ∀ i cs, test i = some cs → width = cs.length
  fit : ∀ i, (send i).length = width

variable {r : Row n} {rs : List (Row n)} {f : Fin n → Name}

def widths (rs : List (Row n)) := rs.map Row.width

def cost (w : List Nat) := (w.map (· + 2)).sum

def heard (rs : List (Row n)) (i j : Fin n) :=
  ∀ r ∈ rs, passes (r.test i) (r.send j) = true

def Isolates (rs : List (Row n)) := ∀ i j, heard rs i j ↔ i = j

def Cert : List (Row n) → Fin n → Name → Prop
  | [],_,[] => True
  | r::rs,i,a::x => witness (r.test i) (r.send i) a ∧ Cert rs i x
  | _,_,_ => False

def fee (rs : List (Row n)) (i : Fin n) : Int :=
  ((rs.filter (fun r => (r.test i).isSome)).length : Int)

def names (f : Fin n → Name) := (List.finRange n).map f

theorem heard_cons : heard (r::rs) i j ↔ passes (r.test i) (r.send j) = true ∧ heard rs i j := by
  simp [heard]

theorem heard.record (h : heard rs i i) : ∃ x, Cert rs i x := by
  induction rs
  · exact ⟨[],trivial⟩
  rename_i r rs ih
  rw [heard_cons] at h
  obtain ⟨a,m⟩ := has_witness.mp h.1
  obtain ⟨x,d⟩ := ih h.2
  exact ⟨a::x,m,d⟩

theorem Cert.ok (h : Cert rs i x) : possible (widths rs) x := by
  induction rs generalizing x
  · cases x <;> simp_all [widths,possible,Cert]
  rename_i r rs ih
  cases x
  · contradiction
  rw [Cert] at h
  exact ⟨r.fit i ▸ h.1.bound,ih h.2⟩

theorem Cert.price (h : Cert rs i x) : rank x = fee rs i := by
  induction rs generalizing x
  · cases x <;> simp_all [fee,rank,Cert]
  rename_i r rs ih
  cases x
  · contradiction
  rename_i a x
  rw [Cert] at h
  rw [rank,ih h.2]
  cases e : r.test i <;> cases a <;> simp_all [fee,witness]

theorem Cert.deliver (h : Cert rs i x) (b : Cert rs j y) (e : below x y) :
    heard rs i j := by
  induction rs generalizing x y
  · simp [heard]
  rename_i r rs ih
  cases x <;> cases y <;> simp only [Cert] at h b <;> try contradiction
  rw [below] at e
  exact heard_cons.mpr ⟨has_witness.mpr ⟨_,h.1.transfer b.1 e.1⟩,ih h.2 b.2 e.2⟩

end Pinwheel.Collective.Stars
