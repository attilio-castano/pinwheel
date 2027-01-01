import Pinwheel.Collective.StarsSperner

/-! Witness one positive letter in each checked row. A zero in the witness
means the port did not need a letter there. -/
namespace Pinwheel.Collective.Stars

variable {u v m n a b d : Nat} {i j k : Int} {w xs ys : List Nat}
  {cs bs : List Bool} {mask : Option (List Bool)} {x y : Name} {l : Family}

def detects (cs bs : List Bool) := (cs.zipWith (· && ·) bs).any id

def passes (test : Option (List Bool)) (bs : List Bool) :=
  match test with
  | some m => detects m bs
  | none => true

def witness : Option (List Bool) → List Bool → Nat → Prop
  | none, _, a => a = 0
  | some _, _, 0 => False
  | some c, b, j+1 => c[j]? = some true ∧ b[j]? = some true

def lights (u : Nat) (p : Nat → Bool) := (List.range u).map (fun i => p (i+1))

def signal (u a : Nat) := lights u (fun i => i == a)

def demand (u a : Nat) := if a = 0 then none else some (signal u a)

theorem common : detects cs bs = true ↔ ∃ i : Nat, cs[i]? = some true ∧ bs[i]? = some true := by
  rw [detects,List.any_eq_true]
  simp only [id,exists_eq_right,List.mem_iff_getElem?]
  apply exists_congr
  intro i
  rw [List.getElem?_zipWith]
  cases cs[i]? <;> cases bs[i]? <;> simp

theorem has_witness : passes mask bs = true ↔ ∃ a, witness mask bs a := by
  cases mask
  · exact ⟨fun _ => ⟨0,rfl⟩,fun _ => rfl⟩
  rename_i cs
  rw [passes,common]
  constructor
  · rintro ⟨i,e⟩; exact ⟨i+1,e⟩
  rintro ⟨_|i,e⟩
  · contradiction
  exact ⟨i,e⟩

theorem witness.bound (h : witness mask bs a) : a ≤ bs.length := by
  cases mask <;> cases a <;> simp [witness] at *
  exact (List.getElem?_eq_some_iff.mp h.2).choose

theorem witness.transfer {c : Option (List Bool)} {b : List Bool}
    (h : witness mask bs a) (s : witness c b d) (e : a = 0 ∨ a = d) : witness mask b a := by
  rcases e with rfl|rfl
  · cases mask <;> simp_all [witness]
  cases mask <;> cases c <;> cases a <;> simp_all [witness]

theorem length_lights {p : Nat → Bool} : (lights u p).length = u := by
  simp [lights]

theorem bit {p : Nat → Bool} :
    (lights u p)[a]? = some true ↔ a < u ∧ p (a+1) = true := by
  by_cases h : a < u
  · simp [lights,h]
  rw [List.getElem?_eq_none (by rw [length_lights]; omega)]
  simp [h]

theorem get_signal : (signal u d)[a]? = some true ↔ a < u ∧ a+1 = d := by
  simp [signal,bit]

theorem matches_letter (h : a ≤ u) : passes (demand u a) bs = true ↔
    (a = 0 ∨ ∃ i : Nat, a = i+1 ∧ bs[i]? = some true) := by
  cases a
  · simp [passes,demand]
  rename_i a
  simp [demand,passes,common,get_signal]
  grind

theorem choose_letter (h : a ≤ u) : passes (demand u a) (signal u d) = true ↔ (a = 0 ∨ a = d) := by
  rw [matches_letter h]
  simp only [get_signal]
  cases a <;> simp <;> omega

end Pinwheel.Collective.Stars
