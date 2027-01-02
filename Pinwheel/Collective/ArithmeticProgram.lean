import Pinwheel.Collective.ArithmeticTotals

/-! Choose the phase and both aggregate fees on each union of
requests. Preserve the five starts and compose the choices in any order. -/
namespace Pinwheel.Collective.Arithmetic

open Feedback
open Feedback.Weight (charge)

variable {n : Nat} {x y : Colors.SetOf n} {u v w : List Bool}
variable {i j q : Digit} {a b c f g : Motion} {h z r s : Int}
variable {k l : Nat} {d e : Bool → Int} {t : Bool}

def Request (g : Motion) (p : Colors.SetOf n → Digit)
    (d : Colors.SetOf n → Bool → Int) :=
  ∃ a : Colors.SetOf n → Motion, (∀ x, Represents g (p x) (d x) (a x)) ∧
    Five.Program (fun x => (a x).dest) (fun x => (a x).fee)

def bare : Motion := ⟨rotate,0⟩

theorem program (lib : Index.Complete 24) (h : Cycle g)
    (p : Colors.SetOf n → Digit) (d : Colors.SetOf n → Bool → Int) :
    Request g p d ↔ (∀ x, Compatible g (p x) (d x)) ∧ Five.Profile (fun x => d x true) := by
  unfold Request
  have run (a : Colors.SetOf n → Motion) (ok : ∀ x, Represents g (p x) (d x) (a x)) :
      Five.Program (fun x => (a x).dest) (fun x => (a x).fee) ↔
      Five.Profile (fun x => d x true) := by
    rw [Five.law lib (fun x => h.oneOrbit (ok x).1)]
    exact iff_of_eq (congrArg Five.Profile (funext fun x => congrFun (ok x).2.2 true))
  constructor
  · rintro ⟨a,ok,compiled⟩
    exact ⟨fun x => (ok x).fits h,(run a ok).mp compiled⟩
  rintro ⟨fit,sums⟩
  obtain ⟨a,ok⟩ := Classical.axiomOfChoice (fun x => (realizes h).mpr (fit x))
  exact ⟨a,ok,(run a ok).mpr sums⟩

theorem independent (lib : Index.Complete 24) (h : Cycle g) (s : Split g)
    (p : Colors.SetOf n → Digit) (d : Colors.SetOf n → Bool → Int) :
    Request g p (fun x t => 5 * d x t) ↔ Five.Profile (fun x => 5 * d x true) := by
  rw [program lib h]
  exact and_iff_right (fun x => (s.free _ _).mpr (fun _ => Int.mul_emod_right _ _))

theorem releaseCycle : Cycle (shift 0 1) := by
  unfold Cycle Function.Surjective
  decide +kernel

theorem bareCycle : Cycle bare := by
  unfold Cycle Function.Surjective
  decide +kernel

theorem releaseTotal : Faithful (shift 0 1) := by
  apply (determined releaseCycle).mpr
  intro h
  have := h true
  simp at this

theorem freePhase : Split bare := by
  exact fun _ => rfl

theorem bareFee (k : Nat) : (power bare k).fee = 0 := by
  induction k
  · rfl
  rename_i k ih
  ext s i
  simp [power,follow,ih,show bare.fee = 0 from rfl]

theorem bareStep (rep : Represents bare i d a) (t : Bool) (q : Digit) :
    a.dest q = orbit bare q i ∧ 5 * a.fee t q = d t := by
  obtain ⟨c,rfl⟩ := rep.formula bareCycle
  refine ⟨rfl,?_⟩
  rw [← rep.2.2,form_sum bareCycle]
  simp [form,follow,bareFee,uniform,show bare.fee = 0 from rfl]

theorem bareAdds : ∀ i q, orbit bare q i = q+i := by
  decide +kernel

end Pinwheel.Collective.Arithmetic
