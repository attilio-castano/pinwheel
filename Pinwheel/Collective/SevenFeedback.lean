import Pinwheel.Collective.SevenLaunch

/-! A criterion for substituting an entire cold execution in a live network.
The wire function is instantaneous and reads only pre-edge outputs. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady

/-- The circuit may send different bits to different chips.
An external driver may change its mind on every edge. -/
structure Circuit (ι : Type) where
  program : ι → Program
  count : ι → BitVec 16
  wire : Nat → (ι → Pins) → ι → BitVec 2

namespace Circuit

variable {ι : Type} {a : Nat} (c : Circuit ι) {s : ι → State a}

def cold (a : Nat) (_ : ι) := fresh a

def sample (t : Nat) (v : ι → State a) := c.wire t (fun j => (v j).pins)

def run (s : ι → State a) : Nat → ι → State a
  | 0 => s
  | t+1 => let v := run s t
           fun i => let x := c.sample t v i
                    let cmd := if t = 0 then launch (c.count i) (s i).generation x else idle x
                    step (c.program i) cmd (v i)

def raw (s : ι → State a) (t : Nat) := c.sample t (c.run s t)

def Compatible (s : ι → State a) := ∀ i,
  atLaunch (c.program i) (c.raw s 0 i) = atLaunch (c.program i) (c.raw (cold a) 0 i)

def EqualAt (s : ι → State a) (t : Nat) := ∀ i,
  c.run s t i = stamp (c.run (cold a) t i) (s i).generation ((s i).transfer+1)

theorem follows (s : ι → State a) (t i) : c.run s (t+2) i =
    step (c.program i) (idle (c.raw s (t+1) i)) (c.run s (t+1) i) := by
  rfl

theorem driveOne (ok : ∀ i, Free (s i)) (i) :
    (c.run s 1 i).pins = (c.run (cold a) 1 i).pins := by
  change (resume (c.program i) (s i) (c.count i) [c.raw s 0 i]).pins = _
  rw [(ok i).first]
  rfl

theorem wireOne (ok : ∀ i, Free (s i)) :
    c.raw s 1 = c.raw (cold a) 1 := by
  unfold raw sample
  rw [funext (c.driveOne ok)]

theorem driveTwo (ok : ∀ i, Free (s i)) (i) :
    (c.run s 2 i).pins = (c.run (cold a) 2 i).pins := by
  change (resume (c.program i) (s i) (c.count i) [c.raw s 1 i,c.raw s 0 i]).pins =
    (actual a (c.program i) (c.count i) [c.raw (cold a) 1 i,c.raw (cold a) 0 i]).pins
  rw [(ok i).same,c.wireOne ok,shift,shift]
  rfl

theorem wireTwo (ok : ∀ i, Free (s i)) :
    c.raw s 2 = c.raw (cold a) 2 := by
  unfold raw sample
  rw [funext (c.driveTwo ok)]

theorem third (ok : ∀ i, Free (s i)) :
    c.Compatible s ↔ c.EqualAt s 3 := by
  have hot (i) : c.run s 3 i = stamp (actual a (c.program i) (c.count i)
      [c.raw (cold a) 2 i,c.raw (cold a) 1 i,c.raw s 0 i]) (s i).generation ((s i).transfer+1) := by
    rw [← c.wireTwo ok,← c.wireOne ok]
    exact (ok i).same (c.program i) (c.count i) (c.raw s 2 i) (c.raw s 1 i) [c.raw s 0 i]
  have old (i) : c.run (cold a) 3 i = actual a (c.program i) (c.count i)
      [c.raw (cold a) 2 i,c.raw (cold a) 1 i,c.raw (cold a) 0 i] := rfl
  constructor
  · intro h i
    rw [hot,old]
    exact congrArg (fun u => stamp u (s i).generation ((s i).transfer+1))
      (forget a (c.count i) (h i) (h := [_,_]) (by simp))
  intro h i
  have eq := h i
  rw [hot,old] at eq
  apply (remembers a _ (c.count i) _ _ (c.raw (cold a) 2 i) (c.raw (cold a) 1 i)).mp
  have ph := congrArg State.phase eq
  exact ph

theorem wiring {t : Nat} (ok : c.EqualAt s t) :
    c.raw s t = c.raw (cold a) t := by
  unfold raw sample
  have same : (fun i => (c.run s t i).pins) = (fun i => (c.run (cold a) t i).pins) := by
    funext i
    rw [ok i]
    rfl
  rw [same]

theorem restart (ok : ∀ i, Free (s i)) :
    c.Compatible s ↔ ∀ t, 3 ≤ t → c.EqualAt s t := by
  constructor
  · intro good t late
    induction late
    · exact (c.third ok).mp good
    rename_i t late ih
    cases t
    · contradiction
    intro i
    rw [follows,follows,c.wiring ih,ih i,stamp_step]
  intro every
  exact (c.third ok).mpr (every 3 (Nat.le_refl 3))

end Circuit

end Pinwheel.Collective.Seven.Machine
