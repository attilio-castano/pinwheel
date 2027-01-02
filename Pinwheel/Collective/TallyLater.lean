import Pinwheel.Collective.SampleLineBank
import Pinwheel.Collective.TallyBoard

/-! Match the abstract charges against the nominal four-clock stream, then lift them to delayed pulses. -/
namespace Pinwheel.Collective.Tally

open Histogram Program.StreamingReady Pipeline

variable {a f t n i j : Nat} {p : Program} {h : Execution a p}
variable {w : List Mask} {u : List Bool} {xs : List Slot}
open Cycle (Profile hits act)
open Feedback.Drain (Fell)
open Strobe (Chip)

variable {I : Type} {party : I → Chip a} {lists : I → List Slot} {r : Fin 256}
variable {k c e u₀ b l m : Nat} {z : Program} {y : Execution a z}
open SampleLine (Ballot sameFee)

variable {lag : I → Nat}

theorem literal (w : List Mask) (xs : List Slot) :
    hits 1 0 (payload w xs) = hits 4 0 (scan w xs) ∧
    hits 2 0 (payload w xs) = hits 8 0 (scan w xs) ∧
    act 1 (payload w xs) 0 = 0 ∧ act 2 (payload w xs) 0 = 0 := by
  have one := sameFee 1 (by decide) (payload w xs)
  have two := sameFee 2 (by decide) (payload w xs)
  have rest := (accumulated w xs).2.2
  rw [rawOf,Nat.mul_one] at one
  rw [rawOf,show 4*2=8 by decide] at two
  omega

structure Later (party : I → Chip a) (lists : I → List Slot) (lag : I → Nat)
    (w : List Mask) (h : Execution a p) (y : Execution a z) (f t : Nat) (xs : List Slot) : Prop where
  live : Nonempty I
  lead : f+3 ≤ t
  offset : ∀ m, lag m ≤ 1
  joint : Joint xs lists
  send : ∀ m, Send (party m).run f (t+lag m) (payload w (lists m))
  one : Meter.Start (guard 0) h f (lengthC w.length xs.length)
  two : Meter.Start (guard 4) y f (lengthE w.length xs.length)
  netC : Line party h f
  netE : Line party y f

theorem Later.dates (s : Later party lists lag w h y f t xs) :
    ∃ a b, a ≤ 1 ∧ b ≤ 1 ∧ Fell h (dateC t w xs+a) ∧ Fell y (dateE t w xs+b) := by
  have votes : Ballot party (fun m => payload w (lists m)) lag f t (payload w xs) :=
    ⟨s.live,s.lead,s.offset,s.joint.expandAll w,s.send⟩
  obtain ⟨hc,he,ac,ae⟩ := literal w xs
  obtain ⟨lc,le⟩ := reserves w xs
  obtain ⟨a,la,c⟩ := votes.fall s.netC s.one (k := 1) rfl (by decide) (by rwa [hc])
  obtain ⟨b,lb,e⟩ := votes.fall s.netE s.two (k := 2) rfl (by decide) (by rwa [he])
  refine ⟨a,b,la,lb,?_,?_⟩
  · simpa only [Meter.date,hc,ac,Nat.add_zero,Nat.one_mul,width,← Nat.mul_assoc,
      dateC,stop,origin] using c
  simpa only [Meter.date,he,ae,Nat.add_zero,width,← Nat.mul_assoc,
    show 4*2=8 by decide,dateE,stop,origin] using e

theorem absorb (hi : b < m) (t n k : Nat) :
    readBill t m n (stop t m n k+b) = readBill t m n (stop t m n k) := by
  have pos : 0 < m := by omega
  rw [readBill,readBill,stop,Nat.add_assoc,Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left,Nat.mul_add_div pos,Nat.div_eq_of_lt hi,Nat.add_zero,
    Nat.mul_div_cancel_left _ pos]

theorem skewResult (read : Int → Int → Four) (t : Nat) (w : List Mask) (xs : List Slot)
    (left : c ≤ 1) (right : e ≤ 1) :
    observe read t w.length xs.length (dateC t w xs+c) (dateE t w xs+e) =
      read (dot (bill X w) (bins xs)) (dot (bill Y w) (bins xs)) := by
  rw [← result read t w xs]
  unfold observe dateC dateE
  rw [absorb (by omega : c < 4),absorb (by omega : e < 8)]

theorem Later.full (s : Later party lists lag (long 32 3) h y f t xs) (le : xs.length ≤ 1008) :
    65*xs.length ≤ 65535 ∧ lengthC 64 xs.length ≤ 65535 ∧ lengthE 64 xs.length ≤ 65535 ∧
    ∃ c e, Fell h c ∧ Fell y e ∧ max c e ≤ t+520137 ∧
      observe (longRead 32 3 845 xs.length) t 64 xs.length c e = bins xs := by
  obtain ⟨a,b,la,lb,c,e⟩ := s.dates
  obtain ⟨len,x,y⟩ := longFees (by decide : 1 ≤ 3) (by decide : 3 ≤ 32)
  refine ⟨by omega,?_,?_,_,_,c,e,?_,?_⟩
  · unfold lengthC
    omega
  · unfold lengthE
    omega
  · unfold dateC dateE stop origin lengthC lengthE
    rw [len]
    omega
  rw [show 64 = (long 32 3).length from len.symm,skewResult _ _ _ _ la lb,x,y]
  exact longDecode ⟨-24,by decide⟩ (by omega) (census xs)

end Pinwheel.Collective.Tally
