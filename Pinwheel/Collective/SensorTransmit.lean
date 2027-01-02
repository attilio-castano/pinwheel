import Pinwheel.Collective.SensorTail

/-! Derive every PD_SCK level and the four deadlines together with
the stored 24 bits. The final guard sees the old LSB on its first poll. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady

variable {a f t u i d : Nat} {m : Mode} {h : Device a m.chip}
    {v : BitVec 24}

theorem InputOK.suffix (ok : InputOK h v f d) :
    Tail h (Sensor.bits v) (d+244) (width (m.label v)) (level (m.label v)) := by
  have body := ok.body
  have start := ok.order
  cases m
  case a128 =>
    cases bit : lastBit v
    · simp only [Mode.label,bit,Bool.false_eq_true,↓reduceIte]
      apply close (t:=d+243) (w:=2) body.cut body.rise rfl rfl rfl (by decide)
      · intro i lo hi
        rw [ok.peer i (by omega),last lo hi,bit]
      rw [ok.peer _ (by omega)]
      exact released (by omega)
    simp only [Mode.label,bit,↓reduceIte]
    apply close (t:=d+243) (w:=0) body.cut body.rise rfl rfl rfl (by decide)
    · intro i lo hi
      omega
    rw [ok.peer _ (by omega),last (by omega) (by omega),bit]
  case b32 =>
    rw [show Mode.b32.label v = .b32 by rfl,← bPattern]
    apply extend (w:=3) body.cut body.rise rfl
    intro cut pin
    apply close (t:=d+255) (w:=0) cut pin rfl rfl rfl (by decide)
    · intro i lo hi
      omega
    rw [ok.peer _ (by omega)]
    exact released (by omega)
  rw [show Mode.a64.label v = .a64 by rfl,← aPattern,← bPattern]
  apply extend (w:=15) body.cut body.rise rfl
  intro cut pin
  apply extend (w:=3) cut pin rfl
  intro next top
  apply close (t:=d+267) (w:=0) next top rfl rfl rfl (by decide)
  · intro i lo hi
    omega
  rw [ok.peer _ (by omega)]
  exact released (by omega)

theorem InputOK.output (ok : InputOK h v f d) (lo : f < t) :
    (h.state t).pins = out (sck (m.label v) d t) := by
  by_cases early : t < d+244
  · exact ok.body.pins _ lo early
  have tail := ok.suffix.pins (t-(d+244))
  rw [Nat.add_sub_of_le (by omega : d+244 ≤ t)] at tail
  simpa only [sck, if_neg (show ¬t < d+4 by omega),if_neg early] using tail

theorem InputOK.result (ok : InputOK h v f d) :
    Result h (d+244+width (m.label v)) (Sensor.bits v) := by
  exact ok.suffix.result

end Pinwheel.Collective.Sensor
