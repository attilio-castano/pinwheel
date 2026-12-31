import Pinwheel.Collective.FiveMeter

/-! A signed effect on the five phases. Two programs agree here
when their updates and both prices agree on each possible input. -/
namespace Pinwheel.Collective.Arithmetic

open Feedback
open Feedback.Weight (charge)

structure Motion where
  dest : Op
  fee : Fee

def follow (a b : Motion) : Motion := ⟨b.dest ∘ a.dest, a.fee + b.fee.via a.dest⟩

def Commutes (a b : Motion) := follow a b = follow b a

def Does (w : List Bool) (a : Motion) := Pays w a.dest a.fee (fun _ => 0)

variable {n : Nat} {x y : Colors.SetOf n} {u v w : List Bool}
variable {i j q : Digit} {a b c f g : Motion} {h z r s : Int}

@[ext] theorem Motion.ext (same : a.dest = b.dest) (bills : a.fee = b.fee) : a = b := by
  cases a
  cases b
  simp_all

theorem Does.seq (x : Does u a) (y : Does v b) : Does (u ++ v) (follow a b) := by
  exact Pays.seq x y

theorem assoc (a b c : Motion) : follow (follow a b) c = follow a (follow b c) := by
  refine Motion.ext rfl ?_
  ext s q
  simp [follow,Int.add_assoc]

def J (q : Digit) : Int :=
  if q = 0 then 0 else if q = 4 then 2 else 1

def U (a : Motion) (q : Digit) : Int :=
  a.fee false q - 2 * a.fee true q + J q - J (a.dest q)

def V (a : Motion) (q : Digit) : Int :=
  5 * a.fee true q - q.val + (a.dest q).val

@[simp] theorem U_follow (a b : Motion) (q : Digit) :
    U (follow a b) q = U a q + U b (a.dest q) := by
  simp [U,follow]
  omega

@[simp] theorem V_follow (a b : Motion) (q : Digit) :
    V (follow a b) q = V a q + V b (a.dest q) := by
  simp [V,follow]
  omega

theorem states (m : V a q = V b q) : a.dest q = b.dest q := by
  unfold V at m
  apply Fin.ext
  omega

theorem coord (hU : ∀ q, U a q = U b q) (hV : ∀ q, V a q = V b q) : a = b := by
  refine Motion.ext (funext fun q => states (hV q)) ?_
  ext s q
  have x := hU q
  have y := hV q
  unfold U at x
  unfold V at y
  rw [states (hV q)] at x y
  cases s <;> omega

def turn (s : Int) (q : Digit) : Digit :=
  ⟨((q.val + s) % 5).toNat, by omega⟩

def carry (s : Int) (q : Digit) : Int := (q.val + s) / 5

def shift (r s : Int) : Motion := ⟨turn s, ⟨fun t q =>
  if t then carry s q else r + 2 * carry s q - J q + J (turn s q)⟩⟩

@[simp] theorem U_shift (r s : Int) (q : Digit) : U (shift r s) q = r := by
  simp [U,shift]
  omega

@[simp] theorem V_shift (r s : Int) (q : Digit) : V (shift r s) q = s := by
  simp [V,shift,carry,turn]
  omega

@[simp] theorem add (h z r s : Int) : follow (shift h z) (shift r s) = shift (h+r) (z+s) := by
  apply coord <;> simp

theorem shifted (h z r s : Int) : Commutes (shift h z) (shift r s) := by
  simp [Commutes,Int.add_comm]

theorem released : Does [true] (shift 0 1) := by
  unfold Does Pays
  decide +kernel

theorem advances : ∀ q, (shift 0 1).dest q = rotate q := by
  decide +kernel

theorem invariant {α : Type} {k : Digit → α} (step : ∀ i, k (rotate i) = k i) (q : Digit) :
    k q = k 0 := by
  have one : k 1 = k 0 := step 0
  have two : k 2 = k 0 := (step 1).trans one
  have three : k 3 = k 0 := (step 2).trans two
  have four : k 4 = k 0 := (step 3).trans three
  match q with
  | 0 => rfl
  | 1 => exact one
  | 2 => exact two
  | 3 => exact three
  | 4 => exact four

theorem fixedU (ok : Commutes a (shift 0 1)) (q : Digit) : U a q = U a 0 := by
  refine invariant ?_ q
  intro i
  have x := congrArg (fun b => U b i) ok
  simp [advances] at x
  omega

theorem fixedV (ok : Commutes a (shift 0 1)) (q : Digit) : V a q = V a 0 := by
  refine invariant ?_ q
  intro i
  have x := congrArg (fun b => V b i) ok
  simp [advances] at x
  omega

theorem classify : Commutes a (shift 0 1) ↔ a = shift (U a 0) (V a 0) := by
  constructor
  · intro ok
    apply coord
    · simpa using fixedU ok
    simpa using fixedV ok
  intro eq
  rw [eq]
  apply shifted

theorem inj (r s : Int) : Function.Injective (shift r s).dest := by
  intro i j eq
  have k := congrArg Fin.val eq
  simp [shift,turn] at k
  apply Fin.ext
  omega

theorem reversible (ok : Commutes a (shift 0 1)) : Function.Injective a.dest := by
  rw [classify.mp ok]
  apply inj

theorem totalV (a : Motion) (ok : Function.Injective a.dest) :
    V a 0 + V a 1 + V a 2 + V a 3 + V a 4 = 5 * a.fee.sum true := by
  have eq := Five.through ok ⟨fun _ i => i.val⟩ true
  simp only [V,Fee.sum,Fee.via_at] at eq ⊢
  omega

theorem totalU (a : Motion) (ok : Function.Injective a.dest) :
    U a 0 + U a 1 + U a 2 + U a 3 + U a 4 = a.fee.sum false - 2 * a.fee.sum true := by
  have eq := Five.through ok ⟨fun _ => J⟩ true
  simp only [U,Fee.sum,Fee.via_at] at eq ⊢
  omega

@[simp] theorem E (r s : Int) : (shift r s).fee.sum true = s := by
  have eq := totalV _ (inj r s)
  simp only [V_shift] at eq
  omega

@[simp] theorem C (r s : Int) : (shift r s).fee.sum false = 5*r + 2*s := by
  have eq := totalU _ (inj r s)
  simp only [U_shift,E] at eq
  omega

theorem programmable (lib : Index.Complete 24) (u v : Colors.SetOf n → Int) :
    Five.Program (fun x => (shift (u x) (v x)).dest) (fun x => (shift (u x) (v x)).fee) ↔
      Five.Profile v := by
  rw [Five.law lib (fun _ => inj _ _)]
  exact iff_of_eq (congrArg Five.Profile (funext fun x => E (u x) (v x)))

end Pinwheel.Collective.Arithmetic
