import Pinwheel.Collective.TallyCredits

/-! From private calendars, common START and FIFO service to both public falling edges. -/
namespace Pinwheel.Collective.Tally

open Histogram Program.StreamingReady Pipeline

variable {a f t n i j : Nat} {p : Program} {h : Execution a p}
variable {w : List Mask} {u : List Bool} {xs : List Slot}
open Cycle (Profile hits act)
open Feedback.Drain (Fell)
open Strobe (Chip)

variable {I : Type} {party : I → Chip a} {lists : I → List Slot} {r : Fin 256}
variable {k c e u₀ b l m : Nat} {z : Program} {y : Execution a z}

structure Board (party : I → Chip a) (lists : I → List Slot) (w : List Mask)
    (h : Execution a p) (y : Execution a z) (f t : Nat) (xs : List Slot) : Prop where
  hosts : Network party lists w f t xs
  one : Meter.Start (guard 0) h f (lengthC w.length xs.length)
  two : Meter.Start (guard 4) y f (lengthE w.length xs.length)
  netC : Line party h f
  netE : Line party y f

def origin (t k g : Nat) := t+4*(k+1)*g
def dateC (t : Nat) (w : List Mask) (xs : List Slot) :=
  stop (origin t w.length xs.length) 4 (lengthC w.length xs.length) (hits 4 0 (scan w xs))
def dateE (t : Nat) (w : List Mask) (xs : List Slot) :=
  stop (origin t w.length xs.length) 8 (lengthE w.length xs.length) (hits 8 0 (scan w xs))

def observe (read : Int → Int → Four) (t k g c e : Nat) :=
  let x := readBill (origin t k g) 4 (lengthC k g) c
  let y := readBill (origin t k g) 8 (lengthE k g) e
  read (x-y) y

theorem Board.both (s : Board party lists w h y f t xs) :
    Fell h (dateC t w xs) ∧ Fell y (dateE t w xs) := by
  obtain ⟨lc,le⟩ := reserves w xs
  obtain ⟨_,_,a,b,_⟩ := accumulated w xs
  have c := s.one
  have e := s.two
  rw [← Nat.add_sub_of_le (Nat.le_of_lt lc)] at c
  rw [← Nat.add_sub_of_le (Nat.le_of_lt le)] at e
  exact ⟨s.hosts.pay s.netC c (by omega) a,s.hosts.pay s.netE e (by omega) b⟩

theorem result (read : Int → Int → Four) (t : Nat) (w : List Mask) (xs : List Slot) :
    observe read t w.length xs.length (dateC t w xs) (dateE t w xs) =
      read (dot (bill X w) (bins xs)) (dot (bill Y w) (bins xs)) := by
  obtain ⟨lc,le⟩ := reserves w xs
  obtain ⟨c,e,_⟩ := accumulated w xs
  rw [observe,dateC,dateE,settled (by decide) lc,settled (by decide) le,c,e]
  have add (x y v : Four) : dot (x+y) v = dot x v + dot y v := by
    change (x.h+y.h)*v.h+(x.b+y.b)*v.b+(x.a+y.a)*v.a+(x.z+y.z)*v.z = _
    simp only [dot,Int.add_mul]
    omega
  simp [add]

theorem Board.evenCase (s : Board party lists (short n) h y f t xs)
    (size : 3 ≤ n) (lt : (xs.length : Int) < (n : Int)*(n-1)) :
    ∃ c e, Fell h c ∧ Fell y e ∧
      observe (shortRead n xs.length) t (2*n-1) xs.length c e = bins xs := by
  obtain ⟨len,x,y⟩ := shortFees size
  refine ⟨_,_,s.both.1,s.both.2,?_⟩
  rw [show 2*n-1 = (short n).length by omega,result,x,y]
  exact shortDecode (by omega) lt (census xs)

theorem Board.oddCase (s : Board party lists (long n k) h y f t xs)
    {inv : Int} (lo : 1 ≤ k) (hi : k ≤ n) (ok : Inverse n k inv)
    (lt : (xs.length : Int) < (n : Int)*n-k) :
    ∃ c e, Fell h c ∧ Fell y e ∧ max c e ≤ t+(16*n+4)*xs.length+8 ∧
      observe (longRead n k inv xs.length) t (2*n) xs.length c e = bins xs := by
  obtain ⟨len,x,y⟩ := longFees lo hi
  refine ⟨_,_,s.both.1,s.both.2,?_,?_⟩
  · unfold dateC dateE stop origin lengthC lengthE
    rw [len,show (2*n+1)/2 = n by omega]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    omega
  rw [← len,result,x,y]
  exact longDecode ok lt (census xs)

theorem Board.full (s : Board party lists (long 32 3) h y f t xs) (le : xs.length ≤ 1008) :
    65*xs.length ≤ 65535 ∧ lengthC 64 xs.length ≤ 65535 ∧ lengthE 64 xs.length ≤ 65535 ∧
    ∃ c e, Fell h c ∧ Fell y e ∧ max c e ≤ t+520136 ∧
      observe (longRead 32 3 845 xs.length) t 64 xs.length c e = bins xs := by
  have inv : Inverse 32 3 845 := ⟨-24,by decide⟩
  obtain ⟨c,e,one,two,top,read⟩ := s.oddCase (by decide) (by decide) inv (by omega)
  refine ⟨by omega,?_,?_,c,e,one,two,by omega,read⟩
  · unfold lengthC
    omega
  unfold lengthE
  omega

end Pinwheel.Collective.Tally
