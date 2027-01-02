import Pinwheel.Collective.SensorCheck

/-! The full queued word cannot convey additional distinguishable
classes beyond the selected prefix decoder. This includes the case
where one preliminary sample lands at the start of selection. -/
namespace Pinwheel.Collective.Sensor

namespace Plan

def Resolves (r : Plan) (limit : Nat) :=
  ∀ x y i j, i ≤ limit → j ≤ limit → r.word x i = r.word y j → x = y

def readCode (r : Plan) (bits : List Bool) :=
  compress r.stride (bits.drop r.ref.skip)

def Correct (r : Plan) (limit : Nat) :=
  ∀ x i, i ≤ limit → r.readCode (r.word x i) = Sensor.code x

variable {r : Plan} {limit i j : Nat} {x y : Label}

private theorem preliminary (same : i = j ∨ r.first < 10) :
    (times r.first r.stride r.ref.skip).map (signal x 0 i) =
      (times r.first r.stride r.ref.skip).map (signal y 0 j) := by
  apply List.map_congr_left
  intro t mem
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  have hk' := List.mem_range.mp hk
  have ref : r.ref = .data := by
    cases h : r.ref <;> simp [h,Reference.skip] at hk' ⊢
  rw [ref,Reference.skip] at hk'
  have step := r.valid.2.2.2.2.2 ref
  have le := r.shape.2
  rw [step] at le ⊢
  by_cases hit : r.first + 10*k < 240
  · simp [signal,hit]
  rw [show r.first + 10*k = 240 by omega,show i=j by omega]
  cases x <;> cases y <;> simp [signal,delayed,level]

theorem Resolves.ideal (ok : r.Resolves limit) : Samples r.selection := by
  intro a b eq
  apply ok a b 0 0 (Nat.zero_le _) (Nat.zero_le _)
  rw [word,word,preliminary (r:=r) (x:=a) (y:=b) (same:=Or.inl rfl) (i:=0) (j:=0)]
  have zero (z : Label) : delayed z 0 = level z := by
    funext t
    simp [delayed]
  simp [Reference.slip,zero,eq]

theorem Resolves.tolerates (ok : r.Resolves limit) : Tolerates r.selection (r.ref.slip limit) := by
  obtain ⟨a,ma,_,ha⟩ := ok.ideal.gaps.1
  obtain ⟨_,_,ea⟩ := List.mem_map.mp ma
  intro u v b c hb hc eq
  simp only [Reference.slip] at hb hc
  apply ok u v b c (by split at hb <;> omega) (by split at hc <;> omega)
  rw [word,word,preliminary (r:=r) (i:=b) (j:=c) (y:=v) (Or.inr (by omega))]
  have shift (k : Nat) (h : k ≤ if r.ref = .edge then 0 else limit) : r.ref.slip k = k := by
    unfold Reference.slip
    split <;> split at h <;> first | rfl | contradiction | omega
  rw [shift b hb,shift c hc,eq]

theorem ofTolerates (ok : Tolerates r.selection (r.ref.slip limit)) :
    r.Correct limit := by
  intro u b hb
  rw [readCode,drop]
  apply (universal r.shape).mp ok
  unfold Reference.slip
  split <;> omega

theorem Correct.resolves (ok : r.Correct limit) : r.Resolves limit := by
  intro u v b c hb hc eq
  apply Sensor.code.unique
  rw [← ok u b hb,← ok v c hc,eq]

theorem complete : r.Resolves limit ↔ r.Correct limit := by
  exact ⟨fun ok => ofTolerates ok.tolerates, Correct.resolves⟩

end Plan

end Pinwheel.Collective.Sensor
