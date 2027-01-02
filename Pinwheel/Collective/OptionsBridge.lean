import Pinwheel.Collective.OptionsAnnounce

/-! Compare the two machines on exactly the same private
offers. One switches speakers. One resolves the two passes. -/
namespace Pinwheel.Collective.Options

open Classical Crossing
open Formula (Offer Table usable available)

variable {n k h m : Nat} {a b : Offer m} {s : Bool}

variable {x y : Table n k m} {i : Fin n} {b : Fin k}
open Pooling

def sheet (x : Table n k m) : Sheet n k m :=
  fun i b => if (x i b).1 then some (fun a => (x i b).2 a = true) else none

def pair (x y : Table n k m) (s : Sheet n k m) := s = sheet x ∨ s = sheet y

theorem pair.all (f : Sheet n k m → Prop) :
    (∀ u, pair x y u → f u) ↔ f (sheet x) ∧ f (sheet y) := by
  simp [pair,or_imp,forall_and]

theorem pair.cell :
    (need (mergeAll (pair x y)) i b → ∃ a, allow (mergeAll (pair x y)) i b a) ↔
      usable m (x i b) (y i b) := by
  simp only [mergeAll.need,mergeAll.allow,pair.all]
  cases u : (x i b).1 <;> cases v : (y i b).1 <;> simp [need,allow,sheet,u,v,usable]

theorem pair.date (x y : Table n k m) :
    First (mergeAll (pair x y)) (Options.date x y) := by
  have eq (i : Fin n) : feasible (mergeAll (pair x y)) i ↔ ∀ b, usable m (x i b) (y i b) :=
    forall_congr' (fun _ => cell)
  have best := earliest.min (fun i => ∀ b, usable m (x i b) (y i b))
  exact ⟨best.1,fun i yes => best.2.1 _ ((eq i).mp yes),fun lt => (eq _).mpr (best.2.2 lt)⟩

theorem sameDate {first : Fin n → Fin k → Fin m} {z : Nat → Prop}
    (run : Run first (pair x y) z) :
    (∀ j, j ≤ n → (z j ↔ date x y < j)) ∧ hits z (n+1) + date x y = n ∧
    (z n ↔ available n k m x y) := by
  have best := pair.date x y
  exact ⟨fun _ le => run.prefix best le,run.balance best,
    (run.prefix best (Nat.le_refl n)).trans (date.exists x y)⟩

theorem implementation {x y : Table n k 2} (lt : date x y < n)
    (i : Fin n) (atDate : i.val = date x y) (b : Fin k)
    (both : (x i b).1 ∧ (y i b).1) :
    let a := choose (pair x y) i b
    (x i b).2 a ∧ (y i b).2 a := by
  have yes : feasible (mergeAll (pair x y)) i := by
    rw [show i = (⟨date x y,lt⟩ : Fin n) from Fin.ext atDate]
    exact (pair.date x y).hit lt
  have ask : ∀ s, pair x y s → need s i b := by
    rw [pair.all (fun s => need s i b)]
    simp [need,sheet,both.1,both.2]
  have agree := choose.valid yes ask
  rw [pair.all (fun s => allow s _ _ _)] at agree
  simpa [allow,sheet,both.1,both.2] using agree

end Pinwheel.Collective.Options
