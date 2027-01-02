import Pinwheel.Collective.SensorReader

/-! Read the predicted pin signal at the sample times of each actual
receiver. The long version spends 24 bits on the common prefix. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady

variable {a t u i e : Nat} {r : Reader} {h : Device a r.chip} {x : Label}

private theorem prefixOnes (x : Label) (t e : Nat) :
    (times 4 10 24).map (fun k => signal x t e (t+k)) = List.replicate 24 true := by
  have ones : List.replicate 24 true = (List.range 24).map (fun _ => true) := by
    rw [List.map_const',List.length_range]
  rw [ones,times,List.map_map]
  apply List.map_congr_left
  intro i hi
  have hit := List.mem_range.mp hi
  simp only [Function.comp_apply,signal,if_neg (show ¬t+(4+10*i)<t by omega),
    if_pos (show t+(4+10*i)<t+240 by omega),Nat.add_sub_cancel_left,decide_eq_true_eq]
  omega

private theorem fullRead (x : Label) (t e : Nat) :
    Reader.full.ask.map (fun k => signal x t e (t+k)) = Reader.full.word x e := by
  rw [show Reader.full.ask = times 4 10 24 ++ [244,254,264] by decide +kernel]
  rw [List.map_append,prefixOnes]
  change _ ++ _ = _ ++ (three 4 10).map _
  congr 1
  change [signal x t e (t+240+4),signal x t e (t+240+14),signal x t e (t+240+24)] = _
  rw [suffix,suffix,suffix]
  rfl

theorem Reader.code (r : Reader) (x : Label) (t e : Nat) :
    r.ask.map (fun k => signal x t e (r.origin t e+k)) = r.word x e := by
  cases r
  case full => exact fullRead x t e
  case wait =>
    change (Sensor.three 4 10).map _ = (Sensor.three 4 10).map (level x)
    apply List.map_congr_left
    intro k _
    change signal x t e (t+(240+e)+k) = _
    rw [show t+(240+e)+k=t+240+(e+k) by omega,suffix]
    simp [delayed]
  all_goals simp only [origin,offset,suffix]
  all_goals rfl

structure Mounted (h : Device a r.chip) (x : Label) (t e : Nat) : Prop where
  start : Start h 0 r.count
  signal : raw h = Sensor.signal x t e

theorem Mounted.word (ok : Mounted h x t e) :
    values h r.pick (r.origin t e+4) r.count = r.word x e := by
  rw [← r.code x t e]
  simp only [values,Reader.ask,times,List.map_map,picked,ok.signal,Function.comp_def]
  apply List.map_congr_left
  intro i _
  exact congrArg (Sensor.signal x t e) (by omega)

end Pinwheel.Collective.Sensor
