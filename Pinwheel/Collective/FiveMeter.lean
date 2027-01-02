import Pinwheel.Collective.FiveTotals

/-! What a single execution can count, even if its starting state is
unknown to every sender. Require the same answer on every starting state. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback

variable {n : Nat} {x y : SetOf n} {c : Int} {w : Word n}
variable {a b : Fee} {h j : SetOf n → Op} {p q : SetOf n → Fee}

variable {f : SetOf n → Bool} {d : Nat}

def Fees (p : SetOf n → Fee) (f : SetOf n → Bool) (c : Int) (d : Nat) :=
  ∀ y, totalE p y = c + if f y then (d : Int) else 0

def Count (h : SetOf n → Op) (s : Bool) (r : SetOf n → Nat) :=
  ∃ (w : Word n) (k l : Nat), ∀ x i,
    run (phase i) (send w x) = phase (h x i) ∧
    Weight.charge s (phase i) (send w x) = k + r x ∧
    Weight.charge (!s) (phase i) (send w x) = l

def charges (s : Bool) (r : SetOf n → Nat) (x : SetOf n) : Fee :=
  ⟨fun t _ => if t = s then r x else 0⟩

theorem profileFees (low : f x = false) (plan : Fees p f c d) :
    Profile (totalE p) ↔ Premium f d := by
  constructor
  · rintro ⟨v,b,ok,paid⟩
    refine ⟨v,price v x,ok,?_⟩
    intro y
    have zero := plan x
    rw [low,paid] at zero
    have exactFee := plan y
    rw [paid] at exactFee
    simp at zero
    cases r : f y <;> simp [r] at exactFee ⊢ <;> omega
  rintro ⟨v,l,ok,paid⟩
  refine ⟨v,c-l,ok,fun y => ?_⟩
  rw [plan,paid]
  split <;> omega

theorem fixedSend (v : List Bool) (x : SetOf n) :
    send (fixed n (Retry.invert v)) x = v := by
  simp [send,Retry.invert,Function.comp_def]

theorem positive (prog : Program h p) :
    ∃ (w : Word n) (b : Bool → Nat), ∀ x, Pays (send w x) (h x) (p x) (fun s => b s) := by
  obtain ⟨v,b,run⟩ := prog
  let m := (b true).natAbs + (b false).natAbs
  let a := Palette.line false (fun _ => 0) m
  let k : Bool → Int := fun s => ((m * Palette.fee false s : Nat) : Int)
  have paid : Pays a id 0 k := by
    intro q
    refine ⟨Palette.fixed _ _ _ _,fun s => ?_⟩
    simp [a,Palette.paid,k]
  have pos (s : Bool) : 0 ≤ k s + b s := by
    cases s <;> simp [k,m,Palette.fee] <;> omega
  refine ⟨fixed n (Retry.invert a)++v,fun s => (k s+b s).toNat,fun x => ?_⟩
  rw [show send (fixed n (Retry.invert a)++v) x = a ++ send v x by
    simp [send,Retry.invert,Function.comp_def]]
  have eq : (0 : Fee) + (p x).via id = p x := by ext; simp
  have both := paid.seq (run x)
  rw [eq,Function.comp_id] at both
  simpa [Int.toNat_of_nonneg (pos _)] using both

theorem countProgram (s : Bool) (r : SetOf n → Nat) :
    Count h s r ↔ Program h (charges s r) := by
  constructor
  · rintro ⟨v,k,l,ok⟩
    refine ⟨v,fun t => if t = s then (k : Int) else l,fun y i => ⟨(ok y i).1,?_⟩⟩
    intro t
    obtain ⟨_,one,two⟩ := ok y i
    cases t <;> cases s <;> simp [charges,one] at two ⊢ <;> omega
  intro program
  obtain ⟨v,b,all⟩ := positive program
  refine ⟨v,b s,b (!s),fun y i => ⟨(all y i).1,?_,?_⟩⟩
  · have a := (all y i).2 s
    simp [charges] at a
    omega
  have a := (all y i).2 (!s)
  cases s <;> simp [charges] at a ⊢ <;> omega

theorem countC (lib : Index.Complete 24) (hh : Reversible h)
    (r : SetOf n → Nat) : Count h false r := by
  apply (countProgram _ _).mpr
  apply programCommon lib hh (c := 0)
  intro x
  simp [Fee.sum,charges]

theorem countE (lib : Index.Complete 24) (hh : Reversible h) (low : f x = false) :
    Count h true (fun y => if f y then d else 0) ↔ Premium f (5*d) := by
  rw [countProgram,law lib hh]
  apply profileFees (c := 0) low
  intro y
  unfold totalE Fee.sum
  cases r : f y <;> simp [charges,r] <;> omega

end Pinwheel.Collective.Five
