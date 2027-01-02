import Pinwheel.Collective.OptionsSwitch

/-! The suffix is small enough to travel in the space left over
in a fixed-length word, alongside terminal answers. -/
namespace Pinwheel.Collective.Options

open Classical Crossing
open Formula (Offer Table usable available)

variable {n k h m : Nat} {a b : Offer m} {s : Bool}

variable {d r : Nat}

theorem together (left : (2^m+1)^(n*(k+h)+k) ≤ 2^d)
    (right : n+1+(2^m+1)^h ≤ 2^r) :
    ∃ t : Talk (Table (n+1) (k+h) m) Nat, t.depth = d+(r+1) ∧ Talk.correct true date t := by
  have possible (u : Front n k h m) :=
    Talk.transmit (few (tailCount n h m) right) (.inl none) false (reply u)
      (answer k) (k := 1) (fun _ => rfl)
  obtain ⟨rest,ok⟩ := axiomOfChoice possible
  obtain ⟨t,len,eq⟩ := Talk.transmit (Pooling.fit (headCount n k h m) left)
    ((fun _ _ => none),fun _ => none) true (front k h) rest (fun u => (ok u).1)
  refine ⟨t,len,?_⟩
  intro a b
  rw [eq,(ok _).2,answer.read]
  simp [solution]

theorem one (fit : (2^m+1)^(k*n) ≤ 2^d) :
    ∃ t : Talk (Table n k m) Nat, t.depth = d ∧ Talk.correct false date t := by
  let msg := fun x : Table n k m => fun i b => compress (x i b)
  let endAt := fun v : Fin n → Row k m =>
    Talk.endAt (fun x : Table n k m => date x (fun i b => restore (v i b))) (fun _ => 0)
  rw [Nat.pow_mul] at fit
  obtain ⟨t,len,eq⟩ := Talk.transmit (Pooling.fit (((entry m).arrows k).arrows n) fit)
    (fun _ _ => none) false msg endAt (k := 0) (fun _ => rfl)
  refine ⟨t,len,?_⟩
  intro a b
  rw [eq]
  simp [endAt,msg,Talk.run,date,compress.right]

theorem lower (pos : 0 < n) (some : 0 < k) {t : Talk (Table n k m) Nat}
    (ok : Talk.correct s date t) : bits (Formula.classes n k m)+s.toNat ≤ t.depth := by
  obtain ⟨solve,both⟩ := Talk.reduce ok (fun j => decide (j < n))
  have valid : Formula.Solves (available n k m) (Talk.project (fun j => decide (j < n)) t) := by
    intro y x
    simpa only [decide_eq_true_eq,date.exists] using solve y x
  have cost := (Formula.priced s pos some m).2 _ valid both
  rwa [Talk.budget] at cost

theorem exactDate (s : Bool) :
    (∃ t : Talk (Table 512 8 2) Nat, t.depth = 9511+s.toNat ∧ Talk.correct s date t) ∧
    ∀ t : Talk (Table 512 8 2) Nat, Talk.correct s date t → 9511+s.toNat ≤ t.depth := by
  constructor
  · cases s
    · exact one (by decide +kernel)
    exact together (n := 511) (k := 2) (h := 6) (m := 2)
      (d := 9497) (r := 14) (by decide +kernel) (by decide +kernel)
  intro t ok
  rw [←Formula.size]
  exact lower (by decide) (by decide) ok

end Pinwheel.Collective.Options
