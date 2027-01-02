import Pinwheel.Collective.SensorLive

/-! There is exactly one signal consistent with both the digital
converter and the installed Ready program. Neither the gain nor the
launch history is an input to the converter. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady

def sender (s : State a) (m : Mode) (x : Wire) := live s m.chip 24 x

def Attached (s : State a) (m : Mode) (v : BitVec 24) (d : Nat) (x : Wire) :=
  x = response v d (pin (sender s m x))

variable {a d : Nat} {s : State a} {m : Mode} {v : BitVec 24} {x y : Wire}

theorem Attached.unique (one : Attached s m v d x) (two : Attached s m v d y) : x = y := by
  funext t
  induction t using Nat.strongRecOn
  rename_i t ih
  have eq := causal s m.chip 24 ih
  rw [congrFun one t, congrFun two t]
  simp only [response,sender,eq]
  rfl

theorem Free.wave (ok : Free s) (m : Mode) (v : BitVec 24) (d : Nat) :
    InputOK (sender s m (dout v d)) v 0 d := by
  exact ⟨ok.start _ _ (by decide),Nat.zero_le _,fun t _ => live_input _ _ _ _ t⟩

theorem Free.clock (ok : Free s) (m : Mode) (v : BitVec 24) (d : Nat) :
    pin (sender s m (dout v d)) = sck (m.label v) d := by
  funext t
  cases t
  · exact ok.low
  rename_i t
  unfold pin
  rw [(ok.wave m v d).output (Nat.succ_pos t)]
  cases sck (m.label v) d (t+1) <;> rfl

theorem Free.loop (ok : Free s) (m : Mode) (v : BitVec 24) (d : Nat) :
    Attached s m v d (dout v d) := by
  unfold Attached
  rw [ok.clock,respond]

theorem connected (ok : Free s) :
    Attached s m v d x ↔ x = dout v d := by
  constructor
  · exact fun z => z.unique (ok.loop _ _ _)
  rintro rfl
  exact ok.loop _ _ _

theorem transmit (ok : Free s) (wired : Attached s m v d x) :
    pin (sender s m x) = sck (m.label v) d ∧
    Result (sender s m x) (d+244+width (m.label v)) (bits v) := by
  rw [(connected ok).mp wired]
  exact ⟨ok.clock _ _ _,(ok.wave _ _ _).result⟩

end Pinwheel.Collective.Sensor
