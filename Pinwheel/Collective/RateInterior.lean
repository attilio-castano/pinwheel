import Pinwheel.Collective.RateLoops

/-! A bounded gap to every face suffices to program an exact
integer triple (length, C, E) on all five possible paths, without
changing the stored state. Four entry words cover the residues. -/
namespace Pinwheel.Collective.Feedback.Rate

open Index Weight

structure Base where
  pad : Word
  n : Nat
  c : Nat
  e : Nat

def base (i : Fin 4) : Base :=
  match i.val with
  | 0 => ⟨digits 39 0x703637c47f, 84, 46, 24⟩
  | 1 => ⟨digits 43 0x37f11edc47f, 88, 48, 25⟩
  | 2 => ⟨digits 54 0xede07e07c08f, 99, 55, 29⟩
  | _ => ⟨digits 53 0x1c0d34c698c07f, 98, 55, 29⟩

def channel (s : Bool) (c e : Nat) := if s then e else c

def Filled (w : Word) (n c e : Nat) :=
  w.length = n ∧ ∀ q : Digit, run (phase q) w = phase q ∧
    ∀ s : Bool, charge s (phase q) w = channel s c e

def Base.Correct (b : Base) :=
  b.n = b.pad.length + 45 ∧ ∀ q : Digit, arrive b.pad q.val = q.val ∧
    ∀ s, bill s q.val b.pad + bill s q.val (overhead five) = channel s b.c b.e

def Base.make (b : Base) (u v w : Nat) := b.pad ++ blend five u v w

theorem bases : ∀ i, (base i).Correct := by
  unfold Base.Correct
  decide +kernel

theorem Base.fill {b : Base} (ok : b.Correct) (u v w : Nat) :
    Filled (b.make u v w) (b.n+5*u+3*v+24*w) (b.c+2*u+2*v+14*w) (b.e+u+v+8*w) := by
  obtain ⟨len,m⟩ := ok
  constructor
  · have size := span five u v w
    rw [costs.2.2.2.2.2.2.1, costs.2.2.1] at size
    rw [make, List.length_append, size]
    omega
  intro q
  have lt : q.val < 36 := by omega
  have fixed : run (phase q) b.pad = phase q := by
    rw [← represented q, ← (advance _ lt).2, (m q).1]
  have result := mixed (vertices.1 q).2.2 u v w
  rw [make, Feedback.append, fixed]
  refine ⟨(result false).1, fun s => ?_⟩
  rw [charge_append, fixed, (result s).2]
  have fee := (m q).2 s
  rw [← represented q, ← counted lt, ← counted lt]
  cases s <;> simp [channel, Loop.price, five, slow, fast] at fee ⊢ <;> omega

def residue (n c e : Nat) : Fin 4 :=
  if (n-3*e)%2 = 0 then (if c%2 = 0 then 0 else 2)
  else (if c%2 = 0 then 1 else 3)

def fit (n c e x y z : Nat) :=
  let u := (n-3*e-(x-3*z))/2
  let v := (8*c-11*e-n-(8*y-11*z-x))/2
  let w := (2*e-c-(2*z-y))/2
  x+5*u+3*v+24*w = n ∧ y+2*u+2*v+14*w = c ∧ z+u+v+8*w = e

def realize (n c e : Nat) :=
  let b := base (residue n c e)
  b.make ((n-3*e-(b.n-3*b.e))/2)
    ((8*c-11*e-n-(8*b.c-11*b.e-b.n))/2) ((2*e-c-(2*b.e-b.c))/2)

theorem fitted {n c e : Nat} (one : 3*e+12 ≤ n) (two : n+11*e+22 ≤ 8*c)
    (three : c+2 ≤ 2*e) :
    let b := base (residue n c e)
    fit n c e b.n b.c b.e := by
  simp only [residue]
  split <;> split <;> simp [base, fit] <;> omega

theorem saturated {n c e : Nat} (one : 3*e+12 ≤ n) (two : n+11*e+22 ≤ 8*c)
    (three : c+2 ≤ 2*e) : Filled (realize n c e) n c e := by
  let b := base (residue n c e)
  have ok := fitted one two three
  have res := Base.fill (bases (residue n c e)) ((n-3*e-(b.n-3*b.e))/2)
    ((8*c-11*e-n-(8*b.c-11*b.e-b.n))/2) ((2*e-c-(2*b.e-b.c))/2)
  rw [ok.1, ok.2.1, ok.2.2] at res
  exact res

end Pinwheel.Collective.Feedback.Rate
