import Pinwheel.Collective.CoincidenceReceiver

/-! Pair adjacent listener addresses. A port cannot belong to both banks in the same slot. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot Port atSlot wiring groups question reader)
open Duplex (Offer full)
variable {j k n : Nat} {bs cs : List Banks} {g : List Port} {i : Port}

def interleave : List Banks → List (List Box)
  | [] => []
  | b::bs => b.first :: b.last :: interleave bs

def query (j : Nat) : Poll Port :=
  ⟨fun i => if atSlot j i then .left else if atSlot (j+1) i then .right else .silent,full⟩

def code (j : Nat) : Nat → List (Poll Port)
  | 0 => []
  | n+1 => query j :: code (j+2) n

theorem slots : (interleave bs).length = 2*bs.length := by
  induction bs
  · rfl
  rename_i b bs ih
  simp only [interleave,List.length_cons,ih]
  omega

theorem combined : Rectangle.offers (interleave bs) = pay bs := by
  induction bs
  · rfl
  rename_i b bs ih
  unfold Rectangle.offers pay at ih ⊢
  simp [interleave,ih,size,Nat.add_assoc]

theorem unique (e : interleave bs = interleave cs) : bs = cs := by
  induction bs generalizing cs
  · cases cs <;> simp_all [interleave]
  rename_i b bs ih
  cases cs
  · simp [interleave] at e
  rename_i c cs
  simp only [interleave,List.cons.injEq] at e
  exact congr (congrArg List.cons (by cases b; cases c; simp_all)) (ih e.2.2)

theorem distinct : team (query j) .left = atSlot j ∧
    team (query j) .right = atSlot (j+1) := by
  constructor <;> funext i <;> cases i <;> simp [team,query,atSlot] <;> grind

theorem codeSize : (code j n).length = n := by
  induction n generalizing j
  · rfl
  rename_i n ih
  rw [code,List.length_cons,ih]

end Pinwheel.Collective.Coincidence
