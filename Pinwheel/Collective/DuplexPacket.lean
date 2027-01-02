import Pinwheel.Collective.DuplexSequence

/-! One credit per operation plus a reserve suffices even with selective renewal. -/
namespace Pinwheel.Collective.Duplex

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (relay detector Letter out sense slot Board Group Counter plus reserve fixed bus)

variable {ι : Type} {a t n j : Nat} {b : Board a ι} {g : Group ι} {i : ι}
  {s : States ι} {u : Action ι} {r d : Counter ι} {w v : List (Action ι)}

def empty : Pair := ⟨false,false⟩
def full : Pair := ⟨true,true⟩

def rest (c : Pair) : Action ι := ⟨fun _ => .silent,fun _ => empty,c⟩
def reset : Action ι := rest empty
def initial : States ι := fun _ => .live

def close (w : List (Action ι)) := w++[reset]

theorem idle_offer (s : States ι) (c : Pair) (i : ι) :
    offers (rest c) s i = .silent := by
  simp [offers,state,rest]

theorem idle_vote (g : Group ι) (s : States ι) (c : Pair) :
    vote g (rest c) s = empty := by
  simp [vote,idle_offer,empty]

theorem quiet (g : Group ι) (s : States ι) : next g reset s = initial := by
  funext i
  rw [next,reset,idle_vote]
  cases s i <;> rfl

theorem closed (g : Group ι) (s : States ι) (w : List (Action ι)) :
    play g s (close w) = ⟨initial,(play g s w).words++[empty],
      (play g s w).relayHits,(play g s w).detectorHits⟩ := by
  rw [close,concat]
  have e : ∀ s : States ι, vote g reset s = empty := fun q => idle_vote g q empty
  have h : ∀ (s : States ι) (i : ι), offers reset s i = .silent := fun q i => idle_offer q empty i
  simp [chain,play,funext_iff,plus,payR,payD,quiet,e,h,initial,off]

theorem price (g : Group ι) (s : States ι) (w : List (Action ι)) (i : ι) :
    (play g s w).relayHits i ≤ w.length ∧ (play g s w).detectorHits i ≤ w.length := by
  induction w generalizing s
  · simp [play]
  rename_i u w ih
  have e := ih (next g u s)
  have a := Bool.toNat_le (offers u s i != .silent)
  have d := Bool.toNat_le (off (next g u s i))
  simp only [play,payR,payD,List.length_cons]
  omega

open Inhibit (Prepared exactCredit)

def stop (t n : Nat) := t+12*(n+1)

structure Given (b : Board a ι) (g : Group ι) (t : Nat) (w : List (Action ι)) : Prop where
  relayStart : ∀ i ∈ g, Prepared (b.r i) relay t w.length
  detectorStart : ∀ i ∈ g, Prepared (b.d i) detector t w.length
  linked : connect b g t (close w)

theorem Given.run (z : Given b g t w) :
    let x := play g initial w
    Ready b g (stop t w.length) initial
      (reserve w.length x.relayHits) (reserve w.length x.detectorHits) ∧
    watch b g initial t (close w) ∧ observed b g t (w.length+1) = x.words++[empty] := by
  have warm : Ready b g t initial (fixed w.length) (fixed w.length) :=
    ⟨fun i key => (z.relayStart i key).waiting, fun i key => (z.detectorStart i key).waiting⟩
  have R := exactCredit (fun i => (price g initial w i).1)
  have D := exactCredit (fun i => (price g initial w i).2)
  obtain ⟨go,seen⟩ := perform (s:=initial) (r:=reserve w.length (play g initial w).relayHits)
    (d:=reserve w.length (play g initial w).detectorHits) z.linked
    (by rw [closed,R,D]; exact warm) (fun _ _ => Nat.succ_pos _) (fun _ _ => Nat.succ_pos _)
  have ans := observes seen
  rw [closed] at go ans
  have len : (close w).length = w.length+1 := by simp [close]
  rw [len] at go ans
  exact ⟨go,seen,ans⟩

end Pinwheel.Collective.Duplex
