import Pinwheel.Collective.DeadlineTune

/-! Necessary and sufficient conditions for both duration fields, one pulse and 16-bit credits. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}

open Cadence Cycle

def counterRoom (n i : Nat) := 65535-2*n+i

def Fits (A : Nat) (b : Nat → Nat) (Q n i : Nat) :=
  2*n+1 ≤ 65535 ∧ 4*(A+i)*(i+1)+4 ≤ Q+b i+maximumLow (A+i) ∧
    Q+b i+minimumLow (A+i) ≤ 4*(A+i)*counterRoom n i+514

def Timed (A : Nat) (b : Nat → Nat) (Q n i : Nat) :=
  ∃ meter l r, Config A b Q n i meter ∧ 0 < meter.credits ∧ meter.credits ≤ 65535 ∧
    meter.extra = (l : Fin 256).val+(r : Fin 256).val+4

theorem Timed.fits (h : Timed A b Q n i) : Fits A b Q n i := by
  obtain ⟨d,l,r,c,_,cap,endAt⟩ := h
  have rate := c.rate
  simp only [Meter.listener,hear,Profile.stride] at rate
  obtain ⟨k,lt,amount,origin⟩ := c.tune
  have a := Nat.mul_le_mul_left (4*(A+i)) (show i+1 ≤ k from lt)
  have u := Nat.mul_le_mul_left (4*(A+i)) (show k ≤ counterRoom n i by unfold counterRoom; omega)
  unfold Fits maximumLow minimumLow
  omega

theorem Fits.timed (h : Fits A b Q n i) (pos : 0 < A+i) (limit : A+i ≤ 128) :
    Timed A b Q n i := by
  obtain ⟨left,early,late⟩ := h
  have room : i < counterRoom n i := by unfold counterRoom; omega
  obtain ⟨k,gt,le,low,high,l,r,p⟩ := choose_count pos limit room early late
  let meter := Meter.mk low high (2*n+k-i) (l.val+r.val+4)
  unfold counterRoom at le
  refine ⟨meter,l,r,⟨p.rate,k,gt,?_,p.origin⟩,?_,?_,rfl⟩ <;> dsimp [meter] <;> omega

theorem exact_range (pos : 0 < A+i) (limit : A+i ≤ 128) :
    Timed A b Q n i ↔ Fits A b Q n i := by
  exact ⟨Timed.fits,fun h => h.timed pos limit⟩

end Pinwheel.Collective.Deadline
