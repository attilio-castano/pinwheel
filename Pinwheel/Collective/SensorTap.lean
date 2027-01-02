import Pinwheel.Collective.SensorEdges

/-! One passive connection to PD_SCK. Lengthen the low interval
after data by holding the preceding level. A constant delay alone
changes the local origin and leaves the code unchanged. -/
namespace Pinwheel.Collective.Sensor

def cable (c : Wire) (lag hold extra : Nat) : Wire := fun t =>
  if t < lag then false
  else if t < lag+hold then c (t-lag)
  else if t < lag+hold+extra then c (hold-1)
  else c (t-lag-extra)

def signal (x : Label) (r extra t : Nat) :=
  if t < r then false
  else if t < r+240 then decide ((t-r)%10 < 6)
  else delayed x extra (t-(r+240))

variable {x : Label} {r t u d lag extra : Nat}

theorem tap (x : Label) (d lag extra : Nat) :
    cable (sck x d) lag (d+242) extra = signal x (d+4+lag) extra := by
  funext i
  unfold cable signal
  by_cases first : i < lag
  · rw [if_pos first,if_pos (show i < d+4+lag by omega)]
  rw [if_neg first]
  by_cases before : i < lag+(d+242)
  · rw [if_pos before]
    simp only [sck,if_pos (show i-lag < d+244 by omega),if_pos (show i < d+4+lag+240 by omega),
      show i-lag < d+4 ↔ i < d+4+lag by omega,show i-lag-(d+4) = i-(d+4+lag) by omega]
  rw [if_neg before,if_neg (show ¬i < d+4+lag by omega)]
  by_cases kept : i < lag+(d+242)+extra
  · rw [if_pos kept]
    simp only [sck,delayed]
    grind
  rw [if_neg kept]
  simp only [sck,delayed]
  rw [if_neg (show ¬ i-lag-extra < d+4 by omega)]
  by_cases after : d+4+lag+240+extra ≤ i
  · rw [if_neg (by omega),if_neg (by omega),decide_eq_true (by omega),Bool.true_and]
    exact congrArg (level x) (by omega)
  rw [if_pos (by omega),decide_eq_false (by omega)]
  split
  · exact (decide_eq_false (by omega)).symm
  rw [decide_eq_false (by omega),Bool.false_and]

theorem startLow (lt : t < r) : signal x r extra t = false := by
  simp [signal,lt]

theorem startHigh (x r extra) : signal x r extra r = true := by
  simp [signal]

theorem suffix (x r extra k) : signal x r extra (r+240+k) = delayed x extra k := by
  simp only [signal,if_neg (show ¬r+240+k < r by omega),if_neg (show ¬r+240+k < r+240 by omega),
    Nat.add_sub_cancel_left]

theorem gap (lo : r+236 ≤ t) (hi : t < r+240+extra) :
    signal x r extra t = false := by
  unfold signal delayed
  rw [if_neg (by omega)]
  split
  · exact decide_eq_false (by omega)
  rw [decide_eq_false (by omega), Bool.false_and]

theorem alignedHigh (x r extra) : signal x r extra (r+240+extra) = true := by
  rw [suffix]
  cases x <;> simp [delayed,level]

end Pinwheel.Collective.Sensor
