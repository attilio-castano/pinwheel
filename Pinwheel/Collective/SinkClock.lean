import Pinwheel.Collective.GuardClock

/-! The state visible to a raw pin test for an active-low feedback pulse. -/
namespace Pinwheel.Collective.Sink

open Program.StreamingReady Pipeline Cycle

variable {a t n f i j k q m r v : Nat} {p : Program} {h : Execution a p} {d : Profile}

structure Cursor where
  due : Nat
  now : Bool
  soon : Bool
  deriving Inhabited, DecidableEq, Repr

def idle : Cursor := ⟨0,false,false⟩
def pin (b : Bool) : Pins := if b then held else {}
def cell (d : Profile) := d.instructionWith held {}

def ask (c : Cursor) (test : Bool) := c.due == 0 && test

def move (d : Profile) (c : Cursor) (test : Bool) : Cursor :=
  ⟨tick d.stride c.due test, c.soon, d.releases c.due⟩

structure On (d : Profile) (h : Execution a p) (t : Nat) (c : Cursor) (n : Nat) : Prop where
  live : d.liveWith held {} (h.state (t+2)) c.due n
  pc : (h.state (t+2)).pc = 0
  now : (h.state t).pins = pin c.now
  soon : (h.state (t+1)).pins = pin c.soon

variable {c : Cursor} {b : Bool}

theorem busy (on : On d h t c n) : (h.state (t+2)).phase.busy = true := by
  rw [on.live.2.2.1]
  unfold Profile.stage
  repeat' first | split | rfl

theorem address (on : On d h t c n) (spare : c.due = d.lo.val+3 → 0 < n) : (h.state (t+3)).pc = 0 := by
  rw [ticking h (busy on)]
  obtain ⟨op,_,ph,rem,cd,_⟩ := on.live
  have safe : d.lo.val+3 ≤ c.due → (h.state (t+2)).countdown = 0 → 0 < n := by
    intro low z
    simp [Profile.down,show ¬ c.due ≤ d.lo.val+1 by omega,z] at cd
    exact spare (by omega)
  unfold Profile.stage at ph
  repeat' split at ph
  all_goals simp only [clock,engine,ph,op,Profile.instructionWith,Instruction.isStream,on.pc,
    rem, ↓reduceIte]
  all_goals repeat' split
  all_goals first | exact on.pc | rfl | grind

theorem On.advance (on : On d h t c ((ask c b).toNat+n))
    (fuel : c.due = d.lo.val+3 → 0 < n) (sample : d.matchAt h t = b) :
    On d h (t+1) (move d c b) n := by
  subst b
  exact ⟨Profile.advanceWith fuel on.live, address on (by intro e; have := fuel e; omega),
    on.soon, on.live.2.2.2.2.2⟩

theorem On.step (on : On d h t c ((ask c b).toNat+n)) (fuel : 0 < n)
    (sample : d.matchAt h t = b) : On d h (t+1) (move d c b) n := by
  exact on.advance (fun _ => fuel) sample

theorem On.fire (on : On d h t c (n+1))
    (sample : d.matchAt h t = true) (active : c.due = 0) :
    On d h (t+1) (move d c true) n := by
  apply On.advance _ (by omega) sample
  simpa [ask,active,Nat.add_comm 1] using on

theorem On.stay (on : On d h t c n) (fuel : c.due = d.lo.val+3 → 0 < n)
    (no : c.due ≠ 0 ∨ d.matchAt h t = false) :
    On d h (t+1) (move d c false) n := by
  have miss : ask c (d.matchAt h t) = false := by
    rcases no with e|e <;> simp [ask,e]
  have u : move d c false = move d c (d.matchAt h t) := by
    simp [move,tick,show (c.due == 0 && d.matchAt h t) = false from miss]
  rw [u]
  exact On.advance (by simpa [miss] using on) fuel rfl

end Pinwheel.Collective.Sink
