import Pinwheel.Collective.CancelSpace

/-! Write the whole list of counters as one integer, so rounding is paid only once. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

variable [DecidableEq ι]

open Rounds (fact)
open Pointer (permute choices positive)

def numeral (k : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => x + k * numeral k xs

def radix (w : List (Action ι)) (xs : List ι) :=
  numeral (xs.length-1) (code w xs)

variable {ns ms : List Nat}

theorem rangeNum (h : ∀ i ∈ ns, i < n) : numeral n ns < n^ns.length := by
  induction ns
  · simp [numeral]
  rename_i i ns ih
  have a := Nat.mul_le_mul_left n (ih (fun j m => h j (.tail _ m)))
  rw [Nat.mul_succ] at a
  rw [numeral,List.length_cons,Nat.pow_succ,Nat.mul_comm _ n,Nat.add_comm]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (h i (.head _)) _) a

theorem uniqueNum (pos : 0 < n) (h : ∀ i ∈ ns, i < n) (g : ∀ i ∈ ms, i < n)
    (len : ns.length = ms.length) (eq : numeral n ns = numeral n ms) : ns = ms := by
  induction ns generalizing ms
  · cases ms <;> simp_all
  rename_i i ns ih
  cases ms
  · simp at len
  rename_i j ms
  rw [numeral,numeral] at eq
  have id := congrArg (· % n) eq
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h i (.head _)),
    Nat.mod_eq_of_lt (g j (.head _))] at id
  subst j
  congr 1
  apply ih (fun k m => h k (.tail _ m)) (fun k m => g k (.tail _ m)) (by simpa using len)
  exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)

theorem amount (w : List (Action ι)) (nod : xs.Nodup) :
    radix w xs < (xs.length-1)^Admit.edges xs.length := by
  obtain ⟨len,p⟩ := size nod w
  rw [radix,←len]
  exact rangeNum fun i a => by have := p i a; omega

theorem encoding (h : Small w xs) (g : Small v xs) (nod : xs.Nodup) (len : 2 ≤ xs.length) :
    radix w xs = radix v xs ↔ ∀ ys ⊆ xs, ys.Nodup → run w ys = run v ys := by
  rw [←equivalent nod h g]
  obtain ⟨a,p⟩ := size nod w
  obtain ⟨b,q⟩ := size nod v
  constructor
  · exact uniqueNum (n:=xs.length-1) (by omega) (fun i j => by have := p i j; omega)
      (fun i j => by have := q i j; omega) (a.trans b.symm)
  exact congrArg (numeral _)

theorem space (w : List (Action ι)) (nod : xs.Nodup) (len : 2 ≤ xs.length)
    {f : List (Action ι) → Fin m → Fin 2} (d : identifies xs f) :
    radix w xs < 2^(m + (3*Admit.edges xs.length-(xs.length-1))) := by
  exact Nat.lt_of_lt_of_le (amount w nod) (d.gap nod len)

end Pinwheel.Collective.Cancel
