import Pinwheel.Collective.SensorReader

/-! Separate the preliminary samples from the useful ones.
Starting at the first data rise can put a selection bit in the
last prefix position. Keep the exact observations even there. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady

variable {a t u i e : Nat} {r : Plan} {h : Device a r.chip} {x : Label}

private theorem afterData (r : Plan) (x : Label) (t e i : Nat) :
    signal x t e (r.origin t e + (r.first + r.stride*(r.ref.skip+i))) =
      delayed x (r.ref.slip e) (r.first + r.stride*i) := by
  rw [Plan.origin,Nat.mul_add]
  have atTest : t + r.ref.offset e + (r.first + (r.stride*r.ref.skip + r.stride*i)) =
      t+240+((if r.ref = .edge then e else 0) + (r.first+r.stride*i)) := by
    have := r.startOf e
    omega
  rw [atTest,suffix]
  cases k : r.ref <;> simp [Reference.slip,delayed]

private theorem beforeData (r : Plan) (x : Label) (t e i : Nat) (hi : i < r.ref.skip) :
    signal x t e (r.origin t e + (r.first + r.stride*i)) =
      signal x 0 e (r.first + r.stride*i) := by
  have ref : r.ref = .data := by
    cases k : r.ref <;> simp [k,Reference.skip] at hi ⊢
  simp [Plan.origin,ref,Reference.offset,signal,Nat.add_sub_add_left,Nat.not_lt_of_ge (Nat.le_add_right _ _)]

theorem Plan.code (r : Plan) (x : Label) (t e : Nat) :
    r.ask.map (fun k => signal x t e (r.origin t e+k)) = r.word x e := by
  simp only [ask,count,word,selection,times,List.range_add,List.map_append,List.map_map,Function.comp_def]
  congr 1
  · apply List.map_congr_left
    exact fun i hi => beforeData _ _ _ _ _ (List.mem_range.mp hi)
  apply List.map_congr_left
  exact fun i _ => afterData _ _ _ _ _

theorem Plan.drop (r : Plan) (x : Label) (e : Nat) :
    (r.word x e).drop r.ref.skip = r.selection.map (delayed x (r.ref.slip e)) := by
  simpa only [word,times,List.length_map,List.length_range] using (List.drop_left
    (l₁:=(times r.first r.stride r.ref.skip).map (signal x 0 e))
    (l₂:=r.selection.map (delayed x (r.ref.slip e))))

structure Mounted (h : Device a r.chip) (x : Label) (t e : Nat) : Prop where
  start : Start h 0 r.count
  signal : raw h = Sensor.signal x t e

theorem Mounted.word (ok : Mounted h x t e) :
    values h r.pick (r.origin t e+4) r.count = r.word x e := by
  rw [← r.code x t e]
  simp only [values,Plan.ask,times,List.map_map,picked,ok.signal,Function.comp_def,r.period]
  apply List.map_congr_left
  intro i _
  have := r.firstTick
  exact congrArg (Sensor.signal x t e) (by omega)

end Pinwheel.Collective.Sensor
