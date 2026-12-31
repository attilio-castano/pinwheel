import Pinwheel.Collective.ArithmeticOrbit

/-! The centralizer of a priced cycle is exactly a power and two
uniform fees. Its entire action is visible in one execution. -/
namespace Pinwheel.Collective.Arithmetic

open Feedback
open Feedback.Weight (charge)

variable {n : Nat} {x y : Colors.SetOf n} {u v w : List Bool}
variable {i j q : Digit} {a b c f g : Motion} {h z r s : Int}
variable {k l : Nat} {d e : Bool → Int} {t : Bool}

def form (g : Motion) (k : Nat) (d : Bool → Int) := follow (power g k) (uniform d)

def observe (a : Motion) (i : Digit) : Digit × (Bool → Int) := (a.dest i,fun t => a.fee t i)

theorem form_com (g : Motion) (k : Nat) (d : Bool → Int) : Commutes g (form g k d) := by
  exact (Commutes.repeated (a := g) rfl _).seq (constant _ _)

theorem form_sum (h : Cycle g) (k : Nat) (d : Bool → Int) (t : Bool) :
    (form g k d).fee.sum t = (k : Int) * g.fee.sum t + 5 * d t := by
  simp only [form,follow,Fee.sum_add,Five.through (power_inj h.injective k),
    amount h.injective,uniform_sum]

theorem Cycle.unique (h : Cycle g) (ha : Commutes g a) (hb : Commutes g b)
    (eq : observe a i = observe b i) : a = b := by
  have atI : a.dest i = b.dest i := congrArg Prod.fst eq
  have agree : a.dest = b.dest := by
    funext j
    obtain ⟨k,rfl⟩ := h i j
    unfold orbit
    rw [(ha.symm.repeated _).symm.point,atI,(hb.symm.repeated _).point]
  refine Motion.ext agree ?_
  ext t j
  obtain ⟨k,rfl⟩ := h i j
  have eqA := (ha.symm.repeated k.val).bill t i
  have eqB := (hb.symm.repeated k.val).bill t i
  rw [atI] at eqA
  have same : a.fee t i = b.fee t i := congrFun (congrArg Prod.snd eq) t
  unfold orbit
  omega

theorem Cycle.prescribe (h : Cycle g) (i j : Digit) (d : Bool → Int) :
    ∃ k : Digit, ∃ b, observe (form g k.val b) i = (j,d) := by
  obtain ⟨k,rfl⟩ := h i j
  refine ⟨k,fun t => d t - (power g k.val).fee t i,Prod.ext rfl ?_⟩
  funext t
  simp [observe,form,follow,uniform]
  omega

theorem normal (h : Cycle g) :
    Commutes g a ↔ ∃ k : Digit, ∃ d, a = form g k.val d := by
  constructor
  · intro p
    obtain ⟨k,d,eq⟩ := h.prescribe 0 (a.dest 0) (fun s => a.fee s 0)
    exact ⟨k,d,h.unique p (form_com _ _ _) (i := 0) eq.symm⟩
  rintro ⟨k,d,rfl⟩
  apply form_com

theorem Cycle.oneOrbit (h : Cycle g) (ha : Commutes g a) : Function.Injective a.dest := by
  obtain ⟨k,d,rfl⟩ := (normal h).mp ha
  exact power_inj h.injective k.val

theorem Cycle.abelian (h : Cycle g) (ha : Commutes g a) (hb : Commutes g b) : Commutes a b := by
  obtain ⟨k,d,rfl⟩ := (normal h).mp hb
  exact (ha.symm.repeated _).seq (constant _ _)

theorem sameForm (h : Cycle g) (eq : form g i.val d = form g j.val e) : i = j ∧ d = e := by
  have one : orbit g 0 i = orbit g 0 j := congrArg (fun a => a.dest 0) eq
  have same := full (h 0) one
  subst j
  refine ⟨rfl,?_⟩
  funext t
  have both := congrArg (fun a => a.fee t 0) eq
  simp [form,follow,uniform] at both
  exact both

theorem flat (h : Cycle g) (ha : Commutes g a) (fix : a.dest i = i) :
    a = uniform (fun t => a.fee t i) := by
  apply h.unique ha (constant g _) (i := i)
  exact Prod.ext fix rfl

theorem cycleFee (h : Cycle g) : power g 5 = uniform g.fee.sum := by
  have eq := flat h (Commutes.repeated (a := g) rfl 5) (i := 0) (congrFun h.lap 0)
  rw [eq]
  apply congrArg uniform
  funext t
  have s := congrArg (fun m => m.fee.sum t) eq
  simp [amount h.injective,uniform_sum] at s
  omega

theorem join (d e : Bool → Int) :
    follow (uniform d) (uniform e) = uniform (fun t => d t + e t) := by
  rfl

theorem combine (g : Motion) (k l : Nat) (d e : Bool → Int) :
    follow (form g k d) (form g l e) = form g (k+l) (fun t => d t + e t) := by
  simp only [form,power_add,← join]
  rw [assoc,← assoc (uniform d),show follow (uniform d) (power g l) = _ from
    (constant (power g l) d).symm,assoc,assoc]

theorem lapFee (h : Cycle g) (k : Nat) (d : Bool → Int) :
    form g (k+5) d = form g k (fun t => g.fee.sum t + d t) := by
  rw [form,power_add,cycleFee h,assoc,join]
  rfl

theorem carryFee (h : Cycle g) (i j : Digit) (d e : Bool → Int) :
    follow (form g i.val d) (form g j.val e) = form g (i+j).val
      (fun t => d t + e t + if i.val + j.val < 5 then 0 else g.fee.sum t) := by
  rw [combine]
  change _ = form g ((i.val+j.val)%5) _
  by_cases small : i.val + j.val < 5
  · simp [small,Nat.mod_eq_of_lt small]
  have eq : i.val + j.val = (i.val+j.val)%5 + 5 := by omega
  rw [eq,lapFee h]
  simp [← eq,small,Int.add_comm]

end Pinwheel.Collective.Arithmetic
