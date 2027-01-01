import Pinwheel.Collective.HandshakeTag

/-! A single slot takes the symmetric difference of two presence bits while leaving an actual surviving side. -/
namespace Pinwheel.Collective.Handshake

open Duplex
open Inhibit (Group)

variable {ι : Type} {g : Group ι} {s : States ι} {k : ι → Offer} {i : ι} {f : Pair}

def collapse (f : Pair) : Pair :=
  if accept f then empty else f

def parity (f : Pair) := f.left ^^ f.right

def present (f : Pair) := f.left || f.right

theorem again (g : Group ι) (s : States ι) (k : ι → Offer) :
    vote g (duel k) (next g (duel k) s) = collapse (vote g (duel k) s) := by
  rw [votes,votes,collapse]
  split
  · rename_i h
    unfold replies empty
    congr 1
    all_goals simp only [List.any_eq_false]
    all_goals intro i hi
    all_goals rw [step hi,act,h]
    all_goals cases k i <;> simp
  · rename_i h
    unfold replies
    congr 1 <;> apply Bool.eq_iff_iff.mpr <;> rw [List.any_eq_true,List.any_eq_true]
    all_goals constructor <;> rintro ⟨i,hi,e⟩ <;> refine ⟨i,hi,?_⟩
    all_goals simp only [step hi,act,h,Bool.not_false,Bool.true_or,Bool.and_true] at * <;> assumption

theorem xor (g : Group ι) (s : States ι) (k : ι → Offer) :
    present (vote g (duel k) (next g (duel k) s)) = parity (vote g (duel k) s) := by
  rw [again]
  rcases vote g (duel k) s with ⟨l,r⟩
  cases l <;> cases r <;> rfl

variable [DecidableEq ι] {x y : ι}

def ends (x y : ι) : ι → Offer :=
  fun i => if i = x then .left else if i = y then .right else .silent

theorem offered (hx : x ∈ g) (hy : y ∈ g) (ne : x ≠ y) (s : States ι) :
    vote g (duel (ends x y)) s = ⟨free s x,free s y⟩ := by
  rw [votes,replies]
  congr 1 <;> apply Bool.eq_iff_iff.mpr
  all_goals simp [ends]
  all_goals grind

theorem endpoint (hx : x ∈ g) (hy : y ∈ g) (ne : x ≠ y) (s : States ι) :
    let z := next g (duel (ends x y)) s
    free z x = (free s x && !free s y) ∧ free z y = (free s y && !free s x) := by
  dsimp only
  rw [step hx,step hy,act,act,←votes,offered hx hy ne]
  simp [ends,Ne.symm ne,accept]
  cases free s x <;> cases free s y <;> decide +kernel

end Pinwheel.Collective.Handshake
