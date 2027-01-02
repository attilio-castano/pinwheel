import Pinwheel.Collective.SensorSource

/-! The first 24 pulses and the stored data follow from the candidate
input trace alone. The next FETCH has already raised the clock again. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady

variable {a f t u i d : Nat} {m : Mode} {h : Device a m.chip}
    {v : BitVec 24}

structure InputOK (h : Device a m.chip) (v : BitVec 24) (f d : Nat) : Prop where
  start : Start h f 24
  order : f ≤ d
  peer : ∀ t ≥ f, raw h t = dout v d t

structure Body (h : Device a m.chip) (v : BitVec 24) (f d : Nat) : Prop where
  pins : ∀ t, f < t → t < d+244 → (h.state t).pins = out (sck (m.label v) d t)
  cut : Cut (h.state (d+244)) 2 0 (.queued (bits v))
  rise : (h.state (d+244)).pins = out true

private theorem InputOK.begins (ok : InputOK h v f d) :
    Cut (h.state (d+3)) 1 24 (.collecting []) ∧ Shows h (out false) (f+1) (d+4) := by
  obtain ⟨first,pin⟩ := ok.start.fetch
  have row : m.chip.fetch 0 = some ready := by cases m <;> rfl
  have miss : ∀ i, f ≤ i → i < d → reads h low i = false := by
    intro i lo hi
    simp [falling,ok.peer i lo,dout,hi]
  have hit : reads h low d = true := by simp [falling,ok.peer d ok.order,dout]
  obtain ⟨cut,drive⟩ := first.wait (z:=out false) (g:=low) row ok.order (Or.inl rfl) miss hit
  refine ⟨cut,?_⟩
  intro t lo hi
  rcases Nat.eq_or_lt_of_le lo with rfl|after
  · exact pin
  exact drive _ after hi

theorem InputOK.train (ok : InputOK h v f d) : Train h data 1 (d+4) 24 [] := by
  apply ok.begins.1.receive
  · cases m <;> rfl
  all_goals decide

theorem InputOK.bits (ok : InputOK h v f d) :
    values h data (d+4) 24 = Sensor.bits v := by
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  change raw h (d+4+10*i+4-1) = _
  rw [ok.peer _ (by have := ok.order; omega)]
  exact dataPoint lt

theorem InputOK.body (ok : InputOK h v f d) : Body h v f d := by
  have cut := ok.train.cut
  rw [ok.bits,List.nil_append] at cut
  refine ⟨?_,cut,ok.train.pins⟩
  intro t lo hi
  by_cases late : t < d+4
  · rw [ok.begins.2 _ lo late]
    simp [sck,late]
  rw [ok.train.drive (by omega) (show t < d+4+240 by omega)]
  change (if (t-(d+4))%10 < 6 then out true else out false) = _
  simp only [sck,if_neg late,if_pos hi]
  split <;> rename_i hit <;> simp [hit]

end Pinwheel.Collective.Sensor
