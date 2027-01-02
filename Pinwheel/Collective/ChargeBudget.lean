import Pinwheel.Collective.ChargeCode

/-! Bound how many identity words must precede an arbitrary
unweighted program. The price bounds allow unequal endpoints. -/
namespace Pinwheel.Collective.Feedback.Palette

open Rate Index Weight

def lowC : Face := ⟨-5,0,2⟩
def highC : Face := ⟨3,0,-2⟩
def lowE : Face := ⟨0,-5,1⟩

def cMin := [3,0,2,4,1,0,0,1,0,0,0,0,2,2,2,0,0,4,0,0,2,1,2,2,0,0,0,0,0,0,0,0,0,0,2,2]
def cMax := [0,1,0,0,1,1,1,1,2,2,2,2,0,0,0,1,1,0,1,2,0,1,0,0,1,1,2,2,1,1,1,2,2,2,0,0]
def eMin := [0,1,2,3,4,1,0,4,2,1,0,0,2,1,1,0,2,2,2,2,1,3,0,0,2,2,0,0,1,1,1,2,2,2,0,0]

def Limited (f : Face) (p : List Nat) (k : Nat) :=
  Rate.Charges f p ∧ ∀ i : Fin 36, height p i.val ≤ k

theorem caps :
    Limited lowC cMin 4 ∧ Limited highC cMax 2 ∧ Limited lowE eMin 4 ∧ Limited top topPrice 2 := by
  unfold Limited Rate.Charges
  decide +kernel

theorem Limited.enough {f : Face} {p : List Nat} {k : Nat} (ok : Limited f p k)
    (q : Digit) (w : Word) :
    f.x * (charge false (phase q) w : Int) + f.y * (charge true (phase q) w : Int) +
      f.z * w.length ≤ k := by
  have small : q.val < 36 := by omega
  have input : Valid [q.val] := by simpa [Valid]
  have bound := scalar_word ok.1 input w
  have max := ok.2 ⟨arrive w q.val, (advance w small).1⟩
  simp only [Face.excess, total, price, action, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_singleton, Nat.mul_one, Nat.add_zero] at bound
  rw [← represented, ← counted small, ← counted small]
  change height p (arrive w q.val) ≤ k at max
  omega

theorem range (q : Digit) (w : Word) (h : w.length = 24) :
    9 ≤ charge false (phase q) w ∧ charge false (phase q) w ≤ 16 ∧
    4 ≤ charge true (phase q) w ∧ charge true (phase q) w ≤ 8 := by
  have a := caps.1.enough q w
  have b := caps.2.1.enough q w
  have c := caps.2.2.1.enough q w
  have d := caps.2.2.2.enough q w
  simp only [lowC,highC,lowE,top] at a b c d
  omega

def room (w : Word) (t : Bool) (q : Digit) :=
  (if t then 8 else 16) - charge t (phase q) w

def fill (w : Word) (d : Bool → Digit → Nat) (a b : Nat) :=
  code (fun t q => room w t q + d t q) (7+a) (4+b) ++ w

variable {w : Word} {a b : Nat} {d : Bool → Digit → Nat}

theorem span (len : w.length = 24) (d : Bool → Digit → Nat) (a b : Nat) :
    (fill w d a b).length = 635 + 53*a + 60*b := by
  rw [fill, List.length_append, encoded_size, len]
  omega

theorem fill_spec (len : w.length = 24)
    (lo : ∀ q, d false q ≤ a) (hi : ∀ q, d true q ≤ b) (q : Digit) :
    run (phase q) (fill w d a b) = run (phase q) w ∧
    charge false (phase q) (fill w d a b) = 366 + 30*a + 35*b + d false q ∧
    charge true (phase q) (fill w d a b) = 192 + 16*a + 18*b + d true q := by
  have low : ∀ i, room w false i + d false i ≤ 7+a := by
    intro i
    have := lo i
    have := range i w len
    simp [room]
    omega
  have high : ∀ i, room w true i + d true i ≤ 4+b := by
    intro i
    have := hi i
    have := range i w len
    simp [room]
    omega
  obtain ⟨same, feeEq⟩ := encoded (costs := fun t i => room w t i + d t i) low high q
  rw [fill, Feedback.append, charge_append, charge_append, same, feeEq, feeEq]
  have := range q w len
  simp [base, fee, room]
  omega

theorem weighted (complete : Index.Complete 24) (f : Op)
    (lo : ∀ q, d false q ≤ a) (hi : ∀ q, d true q ≤ b) :
    ∃ v : Word, v.length = 635 + 53*a + 60*b ∧ ∀ q : Digit,
      run (phase q) v = phase (f q) ∧
      charge false (phase q) v = 366 + 30*a + 35*b + d false q ∧
      charge true (phase q) v = 192 + 16*a + 18*b + d true q := by
  obtain ⟨u, len, ok⟩ := complete f
  refine ⟨fill u d a b, span len d a b, fun q => ?_⟩
  rw [← ok q]
  exact fill_spec len lo hi q

end Pinwheel.Collective.Feedback.Palette
