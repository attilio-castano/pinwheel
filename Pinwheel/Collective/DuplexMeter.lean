import Pinwheel.Collective.DuplexClear
import Pinwheel.Collective.CadenceMarker

/-! A high-high guard with stride four charges once if any selected offer was missing. -/
namespace Pinwheel.Collective.Duplex

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (relay detector Letter out sense slot Board Group Counter plus reserve fixed bus)

variable {ι : Type} {a t n j : Nat} {b : Board a ι} {g : Group ι} {i : ι}
  {s : States ι} {u : Action ι} {r d : Counter ι} {w v : List (Action ι)}
  {p : Program} {h : Execution a p} {mask : Nat → Pair} {xs : List Pair}

/-- The mask is indexed by the absolute raw start of the slot. -/
def meets (m f : Pair) := (!m.left || f.left) && (!m.right || f.right)

def select (m : Pair) (j : Nat) := (j == 4 && m.left) || (j == 6 && m.right)
def bit (m f : Pair) (j : Nat) := select m j && !select f j

def total (mask : Nat → Pair) (t : Nat) : List Pair → Nat
  | [] => 0
  | f::fs => (meets (mask t) f).toNat + total mask (t+12) fs

def signals (mask : Nat → Pair) (t : Nat) : List Pair → List Bool
  | [] => List.replicate 14 false
  | f::fs => slot (bit (mask t) f) ++ signals mask (t+12) fs

theorem dual (m f : Pair) :
    hits 4 0 (slot (bit m f)) + (meets m f).toNat = 1 ∧ act 4 (slot (bit m f)) 0 = 0 := by
  rcases m with ⟨l,r⟩
  rcases f with ⟨x,y⟩
  cases l <;> cases r <;> cases x <;> cases y <;> decide +kernel

theorem meter_sum (mask : Nat → Pair) (t : Nat) (xs : List Pair) :
    hits 4 0 (signals mask t xs) + total mask t xs = xs.length ∧
    act 4 (signals mask t xs) 0 = 0 ∧ (signals mask t xs).length = 12*(xs.length+1)+2 := by
  induction xs generalizing t
  · exact ⟨rfl,rfl,rfl⟩
  rename_i f fs ih
  have d := dual (mask t) f
  obtain ⟨a,b,c⟩ := ih (t+12)
  rw [signals,hits_append,Cycle.append,d.2,total,List.length_cons,List.length_append,b,c]
  have len : (slot (bit (mask t) f)).length = 12 := by simp [slot]
  exact ⟨by omega,rfl,by omega⟩

theorem size (g : Group ι) (s : States ι) (w : List (Action ι)) :
    (play g s w).words.length = w.length := by
  induction w generalizing s
  · rfl
  rename_i u w ih
  simp [play,ih]

open SelfClock (raw)

def taps (b : Board a ι) (g : Group ι) (h : Execution a p)
    (mask : Nat → Pair) (t : Nat) : List (Action ι) → Prop
  | [] => ∀ j < 14, ∃ y, (h.input (t+j)).rawInputs = raw y false
  | u::w => (∀ j < 12, (h.input (t+j)).rawInputs =
      raw (!low b g t u j) (select (mask t) j)) ∧ taps b g h mask (t+12) w

theorem sample_vote (m f c : Pair) (j : Nat) :
    (select m j && !gate f c j) = bit m f j := by
  by_cases a : j = 4
  · subst j
    simp [select,gate,marker,bit]
  by_cases e : j = 6
  · subst j
    simp [select,gate,marker,bit]
  simp [select,bit,show (j == 4) = false by simp [a],show (j == 6) = false by simp [e]]

theorem samples (z : taps b g h mask t w) (seen : watch b g s t (close w)) :
    Meter.Reads relay h t (signals mask t (play g s w).words) := by
  induction w generalizing s t
  · intro j lt
    simp [play,signals] at lt
    obtain ⟨y,pins⟩ := z j lt
    rw [Profile.matchAt,pins,Inhibit.high]
    simp only [play,signals,List.getElem_replicate]
    rfl
  rename_i u w ih
  obtain ⟨line,tail⟩ := z
  obtain ⟨first,nexts⟩ := seen
  intro j hi
  simp only [play,signals] at hi ⊢
  have len : (slot (bit (mask t) (vote g u s))).length = 12 := by simp [slot]
  by_cases lt : j < 12
  · rw [Profile.matchAt,line j lt,Inhibit.high,first.publicLine j lt,sample_vote,
      List.getElem_append_left (by omega)]
    simp [slot]
  rw [List.getElem_append_right (by omega)]
  simp only [len]
  rw [show t+j = t+12+(j-12) by omega]
  exact ih tail nexts _ (by rw [List.length_append] at hi; omega)

end Pinwheel.Collective.Duplex
