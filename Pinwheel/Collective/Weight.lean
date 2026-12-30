import Pinwheel.Collective.FeedbackMinimum

/-! Count matches, including those still in the output pipeline at
the end of a command. Side false is guard C, true is guard E. -/
namespace Pinwheel.Collective.Feedback.Weight

open Index

def hit (side : Bool) (s : Joint) (b : Bool) :=
  if side then (s.qe == 0 && !b && s.u).toNat
  else (s.qc == 0 && !b && !s.v).toNat

def events (side : Bool) (s : Joint) (b : Bool) :=
  let t := step s b
  let u := step t b
  hit side s b + hit side t b + hit side u b + hit side (step u b) false

def charge (side : Bool) (s : Joint) : List Bool → Nat
  | [] => 0
  | b :: bs => events side s b + charge side (slot s b) bs

def table (side b : Bool) : Nat :=
  if side then if b then 0x3832d0190 else 0x3832d1194
  else if b then 0xc51f350e9 else 0xc51f370ed

def debit (side : Bool) (q : Nat) (b : Bool) := ((table side b).testBit q).toNat

def bill (side : Bool) (q : Nat) : List Bool → Nat
  | [] => 0
  | b :: bs => debit side q b + bill side (hop q b) bs

variable {q : Nat} {side : Bool} {w : List Bool}

theorem event_table : ∀ (i : Fin 36) a b, debit a i b = events a (entry i) b := by
  decide +kernel

theorem counted (small : q < 36) : bill side q w = charge side (entry q) w := by
  induction w generalizing q
  · rfl
  rename_i b bs ih
  obtain ⟨le,eq⟩ := transition ⟨q,small⟩ b
  rw [bill, charge, show debit side q b = events side (entry q) b from event_table ⟨_,small⟩ side b, ih le, eq]

theorem bound (side : Bool) (q : Nat) (w : List Bool) : bill side q w ≤ w.length := by
  induction w generalizing q
  · exact Nat.le_refl _
  rename_i b bs ih
  have := ih (hop q b)
  simp only [bill, debit, List.length_cons]
  cases (table side b).testBit q <;> simp <;> omega

theorem length (side : Bool) (i : Digit) (w : List Bool) :
    charge side (phase i) w ≤ w.length := by
  have lt : i.val < 36 := by omega
  rw [← represented i, ← counted lt]
  exact bound _ _ _

theorem charge_append (side : Bool) (s : Joint) (x y : List Bool) :
    charge side s (x++y) = charge side s x + charge side (run s x) y := by
  induction x generalizing s
  · simp [charge, run]
  rename_i b bs ih
  rw [List.cons_append, charge, charge, ih, Nat.add_assoc]
  rfl

theorem bill_append (side : Bool) (q : Nat) (x y : List Bool) :
    bill side q (x++y) = bill side q x + bill side (arrive x q) y := by
  induction x generalizing q
  · simp [bill, arrive]
  rename_i b bs ih
  rw [List.cons_append, bill, bill, ih, Nat.add_assoc]
  rfl

end Pinwheel.Collective.Feedback.Weight
