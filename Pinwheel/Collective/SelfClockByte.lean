import Pinwheel.Collective.SelfClockRead

/-! Realizing the test in the two sampler pins, with both duration fields at maximum. -/
namespace Pinwheel.Collective.SelfClock

open Program.StreamingReady Pipeline Cycle Sink

variable {K W i j a b n r t s f k x y z : Nat} {d : Profile}
  {p : Program} {h : Execution a p} {u v q : Option Nat} {c : Frame} {w l : List Frame}

def machine (lo hi : Fin 256) : Profile := ⟨lo,hi,3,2⟩

def raw (y b : Bool) : BitVec 2 := BitVec.ofNat 2 (y.toNat+2*b.toNat)

def byte : Profile := machine 255 255

def labels (n : Nat) := List.range' 1 n

variable {lo hi : Fin 256} {g : Nat → Nat}

theorem pins (lo hi : Fin 256) (b u v : Bool) :
    (machine lo hi).guard.matches (raw (!(u || v)) b) = (b && (u || v)) := by
  simp only [machine,Profile.guard]
  cases b <;> cases u <;> cases v <;> decide +kernel

theorem driven (width : 2 ≤ W) (size : K*W = (machine lo hi).stride)
    (pulse : ∀ i, i < K → (h.input (f+i*W)).rawInputs =
      raw (!(c.drive i || sink (h.state (f+i*W)).pins)) (c.gate i))
    (quiet : ∀ i, i < K → ∀ j, f+i*W < j → j < f+(i+1)*W →
      ∃ y, (h.input j).rawInputs = raw y false) :
    Wire K W (machine lo hi) h f c := by
  refine ⟨width,size,?_,?_⟩
  · intro i hi
    rw [Profile.matchAt,pulse i hi,pins]
  · intro i hi j a b
    obtain ⟨y,eq⟩ := quiet i hi j a b
    rw [Profile.matchAt,eq]
    simp only [machine,Profile.guard]
    cases y <;> decide +kernel

theorem label : i ∈ labels n ↔ 0 < i ∧ i ≤ n := by
  simp [labels,List.mem_range']
  constructor
  · rintro ⟨j,h,e⟩
    omega
  · intro h
    exact ⟨i-1,by omega,by omega⟩

theorem panel (a : ∀ i, 0 < i → i ≤ n → 0 < g i ∧ g i ≤ n) :
    Problem (n+1) (labels n) g := by
  refine ⟨List.nodup_range',?_,?_⟩
  · intro i hi
    exact Nat.lt_succ_of_le (label.mp hi).2
  · intro i hi
    have v := a i (label.mp hi).1 (label.mp hi).2
    exact ⟨v.1,Nat.lt_succ_of_le v.2⟩

theorem byteCell : byte.stride = 257*2 ∧
    encode (Sink.cell byte) = 0x402c00000047fff9#64 ∧ encode .halt = 2#64 := by
  decide +kernel

theorem byteTable (table : ∀ i, 0 < i → i ≤ 256 → 0 < g i ∧ g i ≤ 256) :
    ∃ w : List Frame, w.length ≤ 512 ∧
    ∀ i, 0 < i → i ≤ 256 → ∀ {a : Nat} {p : Program} {h : Execution a p} {f},
      Bus 257 2 byte h f (fill i :: w) → On byte h f idle (w.length+2) →
      (∀ u, origin byte w f ≤ u → u < origin byte w f + 1028 →
        byte.matchAt h u = true) →
      p.fetch 1 = some .halt →
      ∃ t, Reply h t ∧ readback byte w f 2 t = (g i, fee i (g i)) := by
  obtain ⟨w,size,use⟩ := (panel table).program
  simp only [labels,List.length_range'] at size
  refine ⟨w,by omega,?_⟩
  intro i hi le a p h f bus on serve halt
  apply use i (label.mpr ⟨hi,le⟩) bus on _ halt
  intro u lo top
  apply serve u lo
  rw [byteCell.1] at top
  unfold fee at top
  split at top <;> omega

end Pinwheel.Collective.SelfClock
