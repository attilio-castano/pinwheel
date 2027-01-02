import Pinwheel.Collective.RadixSeason

/-! One terminal pair of dates encodes two private totals across all rounds. -/
namespace Pinwheel.Collective.Radix

open Inhibit

variable {ι : Type} {g : Group ι} {s : States ι} {i : ι} {o : ι → Bool}
  {xs ys : List (ι → Bool)} {k n x y t : Nat}
  {a b : Bool} {u v : List Bool}

variable {ws : Season ι} {b : Board k ι}

def stop (t : Nat) (ws : Season ι) := t + 12*(data ws + ws.length)

def high (t : Nat) (ws : Season ι) := endTX (stop t ws) (data ws)

theorem cost (ws : Season ι) (hi : i ∈ g) :
    data ws - (replay g ws).relayHits i = charge g i ws - losses g i ws ∧
    losses g i ws ≤ charge g i ws ∧ charge g i ws ≤ data ws := by
  have lim := price g initial (slots ws) i
  rw [credits] at lim
  have pay := bill ws hi
  unfold replay at pay ⊢
  omega

theorem physical (hne : ws ≠ [])
    (sr : ∀ i ∈ g, Prepared (b.r i) relay t (data ws))
    (sd : ∀ i ∈ g, Prepared (b.d i) detector t (data ws))
    (linked : connect b g t (slots ws))
    (drainAt : Clear b g (stop t ws) (data ws)) :
    observed b g t (data ws + ws.length) = answersOf g ws ∧
    ∀ i ∈ g, fetched (b.r i) (stop t ws + (charge g i ws - losses g i ws)*4+4) ∧
      fetched (b.d i) (high t ws + (data ws - charge g i ws)*12+4) := by
  obtain ⟨w,e⟩ := blank hne
  have h := program (b:=b) (g:=g) (t:=t) e
  rw [credits,sizes] at h
  obtain ⟨_,obs,dates⟩ := h sr sd linked drainAt
  refine ⟨obs.trans (record g ws),?_⟩
  intro i hi
  rw [← (cost ws hi).1,← (bill ws hi).1]
  exact ⟨dates.relays i hi,dates.detectors i hi⟩

end Pinwheel.Collective.Radix
