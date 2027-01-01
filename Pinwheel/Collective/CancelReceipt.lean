import Pinwheel.Collective.CancelApply
import Pinwheel.Collective.CancelWorst

/-! A fully renewed detector measures the first time its owner leaves. The length is a sentinel. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

variable [DecidableEq ι]

/-- Zero-based first removal, or the length when still live. -/
def linger : List (Action ι) → List ι → ι → Nat
  | [],_,_ => 0
  | u::w,xs,i => if i ∈ stage u xs then linger w (stage u xs) i+1 else 0

theorem gone (e : i ∉ xs) (w : List (Action ι)) : linger w xs i = 0 := by
  cases w
  · rfl
  rename_i u w
  rw [linger,if_neg (fun a => e (shrinks u xs a))]

theorem sentinel (e : i ∈ xs) : linger w xs i = w.length ↔ i ∈ run w xs := by
  induction w generalizing xs
  · simpa [linger,run]
  rename_i u w ih
  rw [run,linger,List.length_cons]
  split
  · rename_i h
    simpa using ih h
  rename_i h
  simp [show i ∉ run w (stage u xs) from fun a => h (inside w _ a)]

theorem balance (p : present g s xs) (h : held w) (key : i ∈ g) :
    linger w xs i + (play g s w).detectorHits i = w.length := by
  induction w generalizing s xs
  · rfl
  rename_i u w ih
  have q := p.stage (h u (.head _))
  have j := ih q (fun a m => h a (.tail _ m))
  have e : i ∈ stage u xs ↔ Duplex.off (next g u s i) = false := by
    simp [q i,free,key]
  simp only [linger,play,Duplex.payD,List.length_cons,e]
  cases d : Duplex.off (next g u s i)
  · simp only [↓reduceIte,Bool.toNat_false]
    omega
  have z := gone (show i ∉ stage u xs by simp [e,d]) w
  simp only [Bool.true_eq_false,↓reduceIte,Bool.toNat_true]
  omega

theorem bounded (w : List (Action ι)) (xs : List ι) (i : ι) : linger w xs i ≤ w.length := by
  induction w generalizing xs
  · simp [linger]
  rename_i u w ih
  rw [linger,List.length_cons]
  split
  · exact Nat.succ_le_succ (ih _)
  exact Nat.zero_le _

theorem interval (w v : List (Action ι)) (xs : List ι) (i : ι) :
    linger (w++v) xs i =
      if i ∈ run w xs then w.length + linger v (run w xs) i else linger w xs i := by
  induction w generalizing xs
  · simp only [List.nil_append,run,List.length_nil,Nat.zero_add,linger]
    split
    · rfl
    exact gone (by assumption) _
  rename_i u w ih
  rw [List.cons_append,linger,run,List.length_cons,linger,ih]
  by_cases m : i ∈ stage u xs
  · simp only [m,↓reduceIte]
    split <;> omega
  have a : i ∉ run w (stage u xs) := fun e => m (inside w _ e)
  simp [m,a]

theorem loss (e : i ∈ xs) (w : List (Action ι)) (u : Action ι) (v : List (Action ι)) :
    linger (w++u::v) xs i = w.length ↔ i ∈ run w xs ∧ i ∉ stage u (run w xs) := by
  rw [interval,linger]
  have := sentinel (w:=w) e
  by_cases h : i ∈ stage u (run w xs) <;> split <;> simp_all

end Pinwheel.Collective.Cancel
