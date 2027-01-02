import Pinwheel.Collective.StandingsRank

/-! A rank truth table can be programmed by its changes alone. Index one is the highest priority. -/
namespace Pinwheel.Collective.Standings

open Duplex (Action Pair States Phase Offer payD payR vote next play off offers initial full empty)
open Inhibit (Group Counter plus)

variable {ι : Type} {g : Group ι} {s : States ι} {u : Action ι} {w v : List (Action ι)}
  {i j : ι} {k n m t x y z : Nat}
variable {a b c h : Field ι} {p q : Column ι} {xs ys : List (Column ι)}
  {zs : List Nat}
variable {f : ι → Nat} {d : Nat} {rs : List (List (Column ι))}
variable {us vs : List (Field ι)}
variable {β : Type} {emit : β → List (Column ι)} {price : β → Nat → Nat} {ls : List β}

def delta (rule : Nat → Field ι) (j : Nat) : Field ι :=
  fun i => rule (max 1 j) i ^^ rule (j+1) i

def toggles (rule : Nat → Field ι) (k : Nat) := (List.range k).map (delta rule)

def changes (rule : Nat → Field ι) (i : ι) (k : Nat) := (toggles rule k).countP (fun h => h i)

def odd (n : Nat) := decide (n%2 = 1)

/-- The decoder needs the number of changes, a seed bit and an overflow bit.
The full truth table can be discarded after setup. -/
def interpret (seed overflow : Bool) (limit n r d : Nat) :=
  let v := r+d+1-n
  if d = 0 then false else if limit < v then overflow else seed ^^ odd v

variable {rule : Nat → Field ι}

theorem changeTake :
    (toggles rule k).take n = toggles rule (min n k) := by
  rw [toggles,←List.map_take,List.take_range,toggles]

theorem costLimit (h : n ≤ k) : changes rule i n ≤ changes rule i k := by
  have a := congrArg (List.countP (fun h : Field ι => h i)) (List.take_append_drop n (toggles rule k))
  rw [List.countP_append,changeTake,Nat.min_eq_left h] at a
  unfold changes
  omega

theorem oddStep (b : Bool) : odd (n + (if b then 1 else 0)) = (odd n ^^ b) := by
  cases b
  · simp
  · simp [odd]
    apply Bool.eq_iff_iff.mpr
    simp
    omega

theorem recover : (rule 1 i ^^ odd (changes rule i k)) = rule (max 1 k) i := by
  induction k
  · simp [changes,toggles,odd]
  rename_i k ih
  have a : changes rule i (k+1) = changes rule i k + if delta rule k i then 1 else 0 := by
    simp [changes,toggles,List.range_succ]
  rw [a,oddStep,←Bool.xor_assoc,ih,delta]
  rw [←Bool.xor_assoc,Bool.xor_self,Nat.max_eq_right (by omega)]
  simp

theorem changeCost (hi : Member g c i) (yes : a i = true) :
    let m := place g c a us i
    ((toggles rule k).take m).countP (fun h => h i && hasZero us i) =
      changes rule i (min m k) := by
  dsimp only
  rw [changeTake]
  cases y : hasZero us i
  · rw [topPlace hi yes y]
    cases k <;> simp [changes,toggles,List.range_succ,delta]
  · simp [changes]

theorem parity (h : 0 < d) (pos : 0 < m)
    (fee : x+d+(decide (m ≤ k)).toNat = n + changes rule i (min m k)) :
    interpret (rule 1 i) (rule (k+1) i) (changes rule i k) n x d =
      rule (min m (k+1)) i := by
  unfold interpret
  dsimp only
  rw [if_neg (Nat.ne_of_gt h)]
  by_cases p : m ≤ k
  · rw [Nat.min_eq_left p,decide_eq_true p,Bool.toNat_true] at fee
    rw [show x+d+1-n = changes rule i m by omega,if_neg (Nat.not_lt.mpr (costLimit p)),
      recover,Nat.max_eq_right pos,Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega),decide_eq_false p,Bool.toNat_false] at fee
    rw [if_pos (by omega),Nat.min_eq_right (by omega)]

theorem programmable (hi : Member g c i) :
    let w := tape c a (ask us (toggles rule k))
    interpret (rule 1 i) (rule (k+1) i) (changes rule i k)
      w.length (rLeft g w i) (dLeft g w i) =
      (a i && rule (min (place g c a us i) (k+1)) i) := by
  dsimp only
  cases y : a i
  · simp [interpret,(inactiveDates hi y).1]
  have f := answer (us:=us) (hs:=toggles rule k) hi y
  dsimp only at f
  rw [show (toggles rule k).length = k by simp [toggles],changeCost hi y] at f
  rw [Bool.true_and]
  exact parity (positive hi y) (Nat.succ_pos _) f

end Pinwheel.Collective.Standings
