import Pinwheel.Collective.FiveInputs
import Pinwheel.Collective.SerialTiming

/-! Connect explicit samples to the checked host session. This permits
direct use of a measured or modeled input track without editing its
bits with a mask. Times in `supply` start after upload. -/
namespace Pinwheel.Collective
open Pinwheel.Hardware.StreamingReady
open Pinwheel.Program.StreamingReady

namespace Playback

def supply (f : Nat → Mask) (t : Nat) : List Session.Pins → List Session.Pins
  | [] => []
  | i :: ins => {i with rawInputs := f t} :: supply f (t+1) ins

abbrev Read := Nat × Mask × Mask

def reads (t : Nat) : List Session.Pins → List Mask → List Read
  | i :: ins, m :: ms =>
    (if m = 0 then [] else [(t, m, i.rawInputs &&& m)]) ++ reads (t+1) ins ms
  | _, _ => []

def respects (f : Nat → Mask) (x : Read) := f x.1 &&& x.2.1 = x.2.2

theorem full (f : Nat → Mask) (t : Nat) (pins : List Session.Pins) (ms : List Mask)
    (len : pins.length = ms.length)
    (ok : ∀ x ∈ reads t pins ms, respects f x) :
    vary pins ms (fun n => f (t+n)) = supply f t pins := by
  induction pins generalizing t ms
  · rfl
  rename_i i ins ih
  cases ms
  · simp at len
  rename_i m tail
  simp only [List.length_cons, Nat.succ.injEq] at len
  rw [reads] at ok
  have next := ih (t+1) tail len (fun x h => ok x (List.mem_append_right _ h))
  have now : f t &&& m = i.rawInputs &&& m := by
    by_cases zero : m = 0
    · simp [zero]
    exact ok (t, m, i.rawInputs &&& m) (List.mem_append_left _ (by rw [if_neg zero]; exact List.mem_cons_self))
  have restore : ∀ a b m : Mask, b &&& m = a &&& m → substitute a b m = b := by decide +kernel
  rw [vary, supply, Nat.add_zero, restore _ _ _ now, ← next]
  congr 2
  funext n
  rw [show t + (n + 1) = t + 1 + n by omega]

end Playback
namespace Five
open Playback

def obligations : List Read :=
  ((List.range 403).map fun i => (90+i, 2, 0)) ++ [(493,2,2),
    (495,1,0), (496,1,0), (497,1,0), (498,1,1), (500,1,0), (502,1,0), (503,1,1)]

/-- ARM low through tick −1 and high at 0, with the seven levels
of TX_CLK at ticks 2, 3, 4, 5, 7, 9, 10. -/
structure Aligned (f : Nat → Mask) : Prop where
  prior : ∀ i, 90 ≤ i → i < 493 → f i &&& 2 = 0
  launch : f 493 &&& 2 = 2
  low : ∀ k, k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 7 ∨ k = 9 → f (493+k) &&& 1 = 0
  high : ∀ k, k = 5 ∨ k = 10 → f (493+k) &&& 1 = 1

theorem aligned (f : Nat → Mask) (a : Aligned f) (x : Read) (h : x ∈ obligations) :
    respects f x := by
  rw [obligations, List.mem_append] at h
  rcases h with h|h
  · obtain ⟨i,le,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at le
    exact a.prior (90+i) (by omega) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a.launch
  · exact a.low 2 (by decide)
  · exact a.low 3 (by decide)
  · exact a.low 4 (by decide)
  · exact a.high 5 (by decide)
  · exact a.low 7 (by decide)
  · exact a.low 9 (by decide)
  · exact a.high 10 (by decide)

def rawScript (f : Nat → Mask) := supply f 0 (script 1)

def readCheck :=
  ((script 1).length == mask.length) && (reads 0 (script 1) mask == obligations)

theorem use_track (f : Nat → Mask) (a : Aligned f) (test : readCheck) :
    varied f = rawScript f := by
  simp only [readCheck, Bool.and_eq_true, beq_iff_eq] at test
  have h := full f 0 (script 1) mask test.1 (test.2.symm ▸ aligned f a)
  simpa only [Nat.zero_add, varied, rawScript] using h

namespace Serial

structure Start where
  armLead : Int
  armOK : 2722 ≤ armLead ∧ armLead ≤ 20418
  lead : Fin 3 → Int
  leadOK : ∀ n, 3278 ≤ lead n ∧ lead n ≤ 20634
  width : Fin 3 → Int
  widthOK : ∀ n, 20000 ≤ width n ∧ width n ≤ 30000

def Start.rise (p : Start) (n : Fin 3) := 100000 * (n.val : Int) - p.lead n
def Start.fall (p : Start) (n : Fin 3) := p.rise n + p.width n

/-- Digital sampling premise. A single ARM transition and the first
three clock pulses yield known values when the entire input window
is in a stable interval. Other digital samples may take either value. -/
structure Observed (p : Start) (f : Nat → Mask) : Prop where
  before : ∀ t : Nat, 90 ≤ t → 20000*((t : Int)-493)-443+25 ≤ -p.armLead →
    f t &&& 2 = 0
  after : -p.armLead ≤ -2697-25 → f 493 &&& 2 = 2
  high : ∀ (k : Nat) (n : Fin 3), k ≤ 10 →
    p.rise n ≤ 20000*(k : Int)-3253-25 → 20000*(k : Int)-659+25 ≤ p.fall n →
    f (493+k) &&& 1 = 1
  low : ∀ k : Nat, 2 ≤ k → k ≤ 10 → (∀ n : Fin 3,
    p.fall n ≤ 20000*(k : Int)-3253-25 ∨ 20000*(k : Int)-659+25 ≤ p.rise n) →
    f (493+k) &&& 1 = 0

theorem acquisition (p : Start) (f : Nat → Mask) (io : Observed p f) :
    Aligned f := by
  have go := (arm _).mpr p.armOK
  have timing (n : Fin 3) := (lock _).mpr (p.leadOK n) _ (p.widthOK n).1 (p.widthOK n).2
  constructor
  · intro i lo hi
    exact io.before i lo (by omega)
  · exact io.after go.2
  · intro k hk
    apply io.low k (by omega) (by omega)
    intro n
    have pulse := timing n
    unfold captures at pulse
    unfold Start.fall Start.rise
    omega
  intro k hk
  have center : ∃ n : Fin 3, k = 5 * n.val := by
    rcases hk with rfl|rfl
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨n,mid⟩ := center
  have pulse := timing n
  unfold captures at pulse
  apply io.high k n (by omega)
  · unfold Start.rise
    omega
  unfold Start.fall Start.rise
  omega

open Pinwheel.Program.StreamingEthernetCore (idlePins txPins)
open Pinwheel.Program.StreamingEthernetFrame (frameBits)

/-- Expected value on both outputs, including their enables. -/
def level (k : Nat) :=
  if k = 2 ∨ k = 579 then idlePins else txPins (frameBits[k-3]?.getD false)

/-- k = 2 is the rise before the frame and k = 579 the rise afterwards.
All four pre-edge observations come from the certified waveform. -/
theorem at_wire (startup : Package.State 1) (checked : check 1)
    (k : Nat) (lo : 2 ≤ k) (hi : k ≤ 579) (j : Fin 4) :
    wire[8 + 5*k + j.val]? = some (level k) := by
  by_cases off : k = 2 ∨ k = 579
  · rcases off with rfl|rfl
    · decide +revert +kernel
    · decide +revert +kernel
  have h := aperture startup checked ⟨k-3, by omega⟩ j
  unfold trace at h
  rw [(complete startup checked).1] at h
  rw [level, if_neg off, show 8 + 5*k = 23 + 5*(k-3) by omega]
  exact h

/-- At each requested rise, a trace check and two inequalities on the
actual entries of the path table. Stability between observations,
external timing, slew, and correct digital sampling are assumptions. -/
structure Delivered (startup : Package.State 1) (f : Nat → Mask)
    (p : Start) (c o j d : Nat) : Prop where
  session : Works startup (rawScript f)
  inputs : ∀ q ∈ paths, ∀ n, inputValid q.clock (p.lead n) (p.width n)
  drive : ∀ k : Nat, 2 ≤ k → k ≤ 579 → ∀ u : Fin 4,
    ((PublicPins.driveTrace (boot image startup) (rawScript f)).drop 493)[8 + 5*k + u.val]? =
      some (level k)
  outputs : ∀ k : Nat, 2 ≤ k → k ≤ 579 →
    ∀ clock : Nat, clock ≤ c → ∀ out : Nat, out ≤ o →
    ∀ err : Int, -↑(j + k*d) ≤ err → err ≤ ↑(j + k*d) →
    ∀ q ∈ paths, stable q.data 0 (p.lead 2) clock out err ∧
      stable q.enable 0 (p.lead 2) clock out err

theorem deliver (startup : Package.State 1) (f : Nat → Mask)
    (test : check 1) (raw : Works startup (varied f)) (samples : readCheck)
    (p : Start) (io : Observed p f) (c o j d : Nat)
    (time : c + o + j + 579*d ≤ 9879) :
    Delivered startup f p c o j d := by
  rw [use_track f (acquisition p f io) samples] at raw
  refine ⟨raw, ?_, ?_, ?_⟩
  · intro q mem n
    exact input _ _ (p.leadOK n) (p.widthOK n).1 (p.widthOK n).2 q mem
  · intro k lo hi u
    rw [raw.1]
    exact at_wire startup test k lo hi u
  intro k lo hi clock hc out ho err early late q mem
  have all := (full_range _ _ _ _).mpr time
  have last := p.leadOK 2
  exact output (all _ lo hi _ last.1 last.2 _ hc _ ho _ early late) q mem

/-- A concrete track for any admissible pulse train, taking low when
a pulse does not cover a full sampling window. -/
def digital (p : Start) (t : Nat) : Mask :=
  let k := t - 493
  let clk := ∃ n : Fin 3, p.rise n ≤ 20000*(k : Int)-3253-25 ∧
    20000*(k : Int)-659+25 ≤ p.fall n
  (if t < 493 then 0 else 2) ||| (if clk then 1 else 0)

theorem realizable (p : Start) : Observed p (digital p) := by
  constructor
  · intro t _ lo
    have plan := p.armOK
    have pre : t < 493 := by omega
    simp [digital, pre]
    split <;> rfl
  · intro _
    simp [digital]
    split <;> rfl
  · intro k n _ lo hi
    simp [digital]
    rw [if_neg (show ¬493+k < 493 by omega), if_pos ⟨n,lo,hi⟩]
    rfl
  intro k _ _ outside
  simp [digital]
  rw [if_neg (show ¬493+k < 493 by omega)]
  split
  · next h =>
      obtain ⟨n,lo,hi⟩ := h
      have := outside n
      omega
  rfl

end Serial
end Five
end Pinwheel.Collective
