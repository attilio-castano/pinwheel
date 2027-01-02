import Pinwheel.Collective.SensorMargin

/-! Compile a worst-case delay bound into a time-optimal passive
receiver. At equal completion time prefer the smaller upload. -/
namespace Pinwheel.Collective.Sensor

def fastest : Nat → Plan
  | 0 => ⟨.timer,3,3,5,by decide⟩
  | 1 => ⟨.timer,4,4,4,by decide⟩
  | _+2 => ⟨.edge,3,3,5,by decide⟩

variable {r : Plan} {d i t : Nat}

theorem fastestWorks (d : Nat) : (fastest d).Correct d := by
  rw [← Plan.rating]
  rcases d with _|(_|d)
  · exact rfl
  · exact Nat.le_refl _
  exact True.intro

theorem Plan.cost (ok : r.Resolves d) :
    15 + r.ref.slip d ≤ r.stride*r.samples := by
  obtain ⟨a,now|⟨late,b⟩⟩ := (rangeOf r.shape).mp ok.tolerates
  · rw [now]
    rcases a with ⟨_,h,_⟩|⟨_,h|h,_⟩|⟨(⟨_,h⟩|⟨_,h⟩),_⟩ <;> rw [h] <;> omega
  rw [late]
  rcases b with ⟨_,h|h,_⟩ <;> rw [h] <;> omega

theorem lower (ok : r.Resolves d) : t+240+d+20 ≤ r.stop t d := by
  have := Plan.cost ok
  rw [Plan.haltAt]
  unfold Reference.slip at this
  split <;> split at this <;> first | contradiction | omega

theorem fastestTime (d t : Nat) : (fastest d).stop t d = t+240+d+20 := by
  rw [Plan.haltAt]
  rcases d with _|(_|d) <;> simp [fastest] <;> omega

theorem tie (ok : r.Resolves d) (met : r.stop t d = t+240+d+20) :
    (fastest d).source.length ≤ r.source.length := by
  have ⟨_,b⟩ := (rangeOf r.shape).mp ok.tolerates
  rw [Plan.haltAt] at met
  unfold Reference.slip at b
  cases h : r.ref
  · have stride := r.valid.2.2.2.2.2 h
    simp [stride,OneTick,h] at b met
    omega
  · simp [h] at b
    have low : d=0 ∨ d=1 := by omega
    rcases low with rfl|rfl <;> simp [Plan.source,h,fastest]
  rcases d with _|(_|d) <;> simp [Plan.source,h,fastest]

theorem Plan.mono (r : Plan) (le : i ≤ d) :
    r.stop t i ≤ r.stop t d := by
  rw [haltAt,haltAt]
  split <;> omega

theorem optimal (d t : Nat) :
    (fastest d).Correct d ∧
    (∀ i ≤ d, (fastest d).stop t i ≤ t+240+d+20) ∧
    ∀ r : Plan, r.Resolves d → t+240+d+20 ≤ r.stop t d ∧
      (r.stop t d = t+240+d+20 → (fastest d).source.length ≤ r.source.length) := by
  refine ⟨fastestWorks d,?_,fun r ok => ⟨lower ok,tie ok⟩⟩
  intro j le
  rw [← fastestTime d t]
  exact (fastest d).mono le

end Pinwheel.Collective.Sensor
