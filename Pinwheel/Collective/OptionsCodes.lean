import Pinwheel.Collective.OptionsLeast

/-! Charge the two messages by counting all possible words.
Waiving an operation leaves no approvals to send for that item. -/
namespace Pinwheel.Collective.Options

open Classical Crossing
open Formula (Offer Table usable available)

variable {n k h m : Nat} {a b : Offer m} {s : Bool}

abbrev Entry (m : Nat) := Option (Fin m → Bool)
abbrev Row (k m : Nat) := Fin k → Entry m
abbrev Front (n k h m : Nat) := (Fin n → Row (k+h) m) × Row k m
abbrev Back (n h m : Nat) := Option (Fin n) ⊕ Row h m

def compress (x : Offer m) : Entry m := if x.1 then some x.2 else none
def restore : Entry m → Offer m
  | none => (false,fun _ => false)
  | some v => (true,v)

def front (k h : Nat) (x : Table (n+1) (k+h) m) : Front n k h m :=
  (fun i b => compress (x i.castSucc b),fun b => compress (x (Fin.last n) (b.castAdd h)))

def tail (k h : Nat) (x : Table (n+1) (k+h) m) : Row h m :=
  fun b => compress (x (Fin.last n) (b.natAdd k))

theorem compress.left (x y : Offer m) : usable m (restore (compress x)) y ↔ usable m x y := by
  rcases x with ⟨_|_,p⟩ <;> simp [compress,restore,usable]

theorem compress.right (x y : Offer m) : usable m x (restore (compress y)) ↔ usable m x y := by
  rcases y with ⟨_|_,p⟩ <;> simp [compress,restore,usable]

theorem entry (m : Nat) : Whole (Entry m) (2^m+1) := by
  exact Pooling.optional (Pairs.flags.arrows _)

theorem headCount (n k h m : Nat) : Whole (Front n k h m) ((2^m+1)^(n*(k+h)+k)) := by
  rw [Nat.pow_add,Nat.mul_comm n,Nat.pow_mul]
  exact (((entry m).arrows (k+h)).arrows n).prod ((entry m).arrows k)

theorem tailCount (n h m : Nat) : Few (fun _ : Back n h m => True) ((n+1)+(2^m+1)^h) := by
  have l := Pairs.cover (p := fun u : Back n h m => ∃ i, u = .inl i)
    (Pooling.optional (Pairs.fins n)) Sum.inl (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)
  have r := Pairs.cover (p := fun u : Back n h m => ∃ i, u = .inr i)
    ((entry m).arrows h) Sum.inr (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)
  apply (l.add r).imp
  rintro (_|_) _ <;> simp

theorem few {A : Type} {r : Nat} {p : A → Prop} (bound : Few p n) (room : n ≤ r) : Few p r := by
  obtain ⟨l,le,mem⟩ := bound
  exact ⟨l,Nat.le_trans le room,mem⟩

end Pinwheel.Collective.Options
