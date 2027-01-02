import Pinwheel.Collective.RotationOne

/-! Save every block head once. Each remaining round forwards one
position of every block in order of decreasing offset. -/
namespace Pinwheel.Collective.Rotation

open Concept Classical

variable {V M G : Type} {h j k n s b : Nat}
open Meeting
variable {p : Nat} {x : Subset (Fin n)} {v w : Fin n} {i : Fin s}

abbrev Place (n s : Nat) := Fin n ⊕ Fin s

structure Budget (n s p : Nat) : Prop where
  span : 0 < p
  cap : n ≤ s*p

namespace Budget

variable (b : Budget n s p)

def index (b : Budget n s p) (v : Fin n) : Fin s :=
  ⟨v.val/p, (Nat.div_lt_iff_lt_mul b.span).mpr (Nat.lt_of_lt_of_le v.isLt b.cap)⟩

def sender (b : Budget n s p) (v : Fin n) : Place n s :=
  if v.val%p = 0 then .inr (b.index v) else .inl v

def save (b : Budget n s p) (x y : Place n s) :=
  ∃ v : Fin n, v.val%p = 0 ∧ x = .inl v ∧ y = .inr (b.index v)

def send (b : Budget n s p) (j : Nat) (x y : Place n s) :=
  ∃ v : Fin n, j+v.val%p = p ∧ x = b.sender v ∧ y = .inl (addr 1 v)

def pulse (b : Budget n s p) (j : Nat) := if j = 0 then b.save else b.send j
def code (b : Budget n s p) (j : Nat) := column (b.pulse j)

theorem head (a : v.val%p = 0) (c : w.val%p = 0) (eq : b.index v = b.index w) : v = w := by
  have same : v.val/p = w.val/p := congrArg Fin.val eq
  have x := Nat.mod_add_div v.val p; rw [a,same] at x
  have y := Nat.mod_add_div w.val p; rw [c] at y; exact Fin.ext (by omega)

theorem prior (ne : (addr 1 v).val%p ≠ 0) (pos : 0 < p) :
    (addr 1 v).val%p = v.val%p+1 := by
  have hi : 0 < (addr 1 v).val := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero ne) (Nat.mod_le _ _)
  rw [consecutive v hi,← Nat.mod_add_mod] at ne ⊢
  have small := Nat.mod_lt v.val pos
  apply Nat.mod_eq_of_lt; by_cases bound : v.val%p+1 = p
  · rw [bound,Nat.mod_self] at ne; contradiction
  omega

theorem separated (j : Nat) : Separate (b.pulse j) := by
  unfold pulse; split
  · rintro x y z ⟨v,_,_,first⟩ ⟨w,_,next,_⟩; rw [first] at next; contradiction
  rintro x y z ⟨v,a,_,first⟩ ⟨w,c,next,_⟩
  rw [first,sender] at next; split at next
  · contradiction
  rename_i ne; have same := Sum.inl.inj next; subst w
  have order := prior ne b.span; omega

end Budget

end Pinwheel.Collective.Rotation
