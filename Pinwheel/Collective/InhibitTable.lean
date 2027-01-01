import Pinwheel.Collective.InhibitRun

/-! Four clocks of relay latency and a twelve-clock detector stride. -/
namespace Pinwheel.Collective.Inhibit

open Program.StreamingReady Pipeline Cycle Sink

variable {a t n f i j k q m r v : Nat} {p : Program} {h : Execution a p} {d : Profile}
  {c : Cursor}

def relay : Profile := ⟨0,0,3,3⟩
def detector : Profile := ⟨8,0,3,0⟩

inductive Mode where
  | live | early | late
  deriving Repr, DecidableEq

open Mode

def muted (s : Mode) := s != live

def point : Mode → Cursor
  | live => idle
  | early => arc detector 4
  | late => arc detector 5

/-- A live party may relay at 0, otherwise at 1, with 4 clocks of delay. -/
def listen (eligible bit : Bool) (j : Nat) : Letter :=
  ⟨eligible && ((j == 0 && bit) || j == 1),true⟩

def pulse (eligible bit : Bool) (j : Nat) :=
  eligible && ((j == 4 && bit) || j == 5 || (j == 6 && !bit))

def compareAt (present yes other drop : Bool) (j : Nat) : Letter :=
  ⟨present && ((j == 4 && yes) || j == 5 || (j == 6 && other)), j == 4 && drop⟩

def update (s : Mode) (present yes drop : Bool) : Mode :=
  if !present then live
  else if s == late then late
  else if yes && (muted s || drop) then early
  else if muted s then late else live

def hold (s : Mode) (j : Nat) := (muted s && decide (j ≤ 5)) || (s == late && j == 6)

def localTrace (s s' : Mode) (j : Nat) :=
  hold s j || (muted s' && decide (9 ≤ j)) || (s' == early && j == 8)

theorem relay_table (eligible bit : Bool) :
    run relay idle (slot (listen eligible bit)) =
      ⟨idle,eligible.toNat,slot (pulse eligible bit)⟩ := by
  cases eligible <;> cases bit <;> decide +kernel

theorem detector_table (s : Mode) (present yes other drop : Bool) :
    let s' := update s present yes drop
    run detector (point s) (slot (compareAt present yes other drop)) =
      ⟨point s',(muted s').toNat,slot (localTrace s s')⟩ := by
  cases s <;> cases present <;> cases yes <;> cases other <;> cases drop <;> decide +kernel

open SelfClock (raw)

theorem high (y b : Bool) :
    relay.guard.matches (raw y b) = (b && y) := by
  cases y <;> cases b <;> decide +kernel

theorem low (y b : Bool) :
    detector.guard.matches (raw y b) = (!b && !y) := by
  cases y <;> cases b <;> decide +kernel

theorem head_pins (on : On detector h t (point s) n) :
    out h t = muted s ∧ out h (t+1) = muted s := by
  rw [out_pin on.now,out_pin on.soon]
  cases s <;> decide +kernel

theorem tail_pins (s : Mode) (present yes drop : Bool) :
    muted (update s present yes drop) = (present && (muted s || (yes && drop))) := by
  cases s <;> cases present <;> cases yes <;> cases drop <;> decide +kernel

end Pinwheel.Collective.Inhibit
