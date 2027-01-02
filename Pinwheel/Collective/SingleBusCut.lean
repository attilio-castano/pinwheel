import Pinwheel.Collective.SingleBusProgram

/-! Use the transfer lemmas from the sensor and the repair together.
One records the pending bits. The other also asks for a zero value
in the unused word. The latter is invariant from a clean state. -/
namespace Pinwheel.Collective.SingleBus

open Program.StreamingReady
open Flow.Quiet.CellRun

def Normal (s : State a) :=
  s.rxUsed.toNat < 32 ∧ (s.rxUsed = 0 → s.rxPartial = 0)

variable {a n t : Nat} {s : State a} {p : Program} {i : Input}
  {j : BitVec 7} {h : Sensor.Device a p}

theorem Normal.clocked (ok : Normal s) : Normal (clock p i s) := by
  obtain ⟨value,size,_⟩ := engine_rx_fields p s
  simp only [Normal,clock,value,size]
  split
  · decide
  split
  · split
    · decide
    have short : s.rxUsed.toNat < 31 := by
      have ne : s.rxUsed ≠ 31 := by grind [State.emittingCapture]
      have := ok.1
      have nz : s.rxUsed.toNat ≠ 31 := fun eq => ne (BitVec.eq_of_toNat_eq eq)
      omega
    have e : (s.rxUsed+1).toNat = s.rxUsed.toNat + 1 := by
      simp [BitVec.toNat_add]
      omega
    refine ⟨by omega,fun z => ?_⟩
    rw [z] at e
    change 0 = _ at e
    omega
  exact ok

theorem Normal.advance (ok : Normal s) : Normal (step p i s) := by
  unfold step
  iterate 4 (split <;> try exact ⟨Nat.zero_lt_succ 31,fun _ => rfl⟩)
  exact ok.clocked

theorem Normal.atTime (ok : Normal (h.state 0)) (u : Nat) : Normal (h.state u) := by
  induction u
  · exact ok
  rename_i v ih
  rw [h.transition]
  exact ih.advance

theorem clean (ok : Normal s) : Cut s j n ↔ Sensor.Cut s j n (.collecting []) := by
  constructor
  · rintro ⟨⟨ph,pc⟩,rem,u,_,empty⟩
    exact ⟨ph,pc,rem,by simp [State.pendingRx,u],empty⟩
  intro v
  have z : s.rxUsed = 0 := BitVec.eq_of_toNat_eq v.book.used
  exact ⟨⟨v.phase,v.pc⟩,v.remaining,z,ok.2 z,v.book.2⟩

structure Silent (h : Sensor.Device a p) (t : Nat) (j : BitVec 7) (n : Nat) : Prop where
  normal : ∀ u, Normal (h.state u)
  cut : Cut (h.state t) j n
  idle : Sensor.Shows h {} 0 (t+1)

structure Loaded (h : Sensor.Device a p) (ops : List Instruction) (n : Nat) : Prop where
  normal : Normal (h.state 0)
  start : Sensor.Start h 90 n
  before : ∀ t ≤ 90, (h.state t).pins = {}
  idle : p.idle = {}
  atRow : ∀ {k op}, ops[k]? = some op → p.fetch k = some op

variable {ops : List Instruction} {w u : Nat}

theorem Loaded.silent (ok : Loaded h ops n) : Silent h 91 0 n := by
  obtain ⟨cut,pins⟩ := ok.start.fetch
  have norm := Normal.atTime (h:=h) ok.normal
  refine ⟨norm,(clean (norm 91)).mpr cut,Sensor.Shows.last ?_ (pins.trans ok.idle)⟩
  exact fun i _ hi => ok.before i (by omega)

theorem Silent.pause (ok : Silent h t j n) (op : p.fetch j.toNat = some (gap w))
    (lo : 4 ≤ w) (hi : w ≤ 514) : Silent h (t+w) (j+1) n := by
  obtain ⟨cut,pins⟩ := constant (h:=h.toExecution) (w:=w) (z:=0) ok.cut op lo hi
  exact ⟨ok.normal,cut,ok.idle.join pins⟩

theorem Silent.wait (ok : Silent h (t+1) j n) (op : p.fetch j.toNat = some waitLow)
    (le : t ≤ u) (room : u-t ≤ 254)
    (first : ∀ i, t ≤ i → i ≤ u → Sensor.raw h i = decide (i < u)) :
    Silent h (u+3) (j+1) n := by
  have before := (clean (ok.normal _)).mp ok.cut
  have neg (i : Nat) : Sensor.reads h test i = !Sensor.raw h i := Sensor.falling h i
  obtain ⟨cut,pins⟩ := before.wait (g:=test) (z:={}) op le (Or.inr room)
    (fun i l r => by rw [neg,first i l (by omega)]; simp [r])
    (by rw [neg,first _ le (Nat.le_refl _)]; simp)
  exact ⟨ok.normal,(clean (ok.normal _)).mpr cut,ok.idle.join pins⟩

theorem pitch (q : Pitch) : ∀ i : Port, i.val < 6 → (shift i q).period = q.move i.val := by
  cases q <;> decide +kernel

theorem Silent.delay (ok : Silent h t j n) (k : Port) (q : Pitch) (src : k.val < 6)
    (op : p.fetch j.toNat = some (shift k q).op) :
    Silent h (t+1+q.move k.val * n) (j+1) 0 := by
  rw [← pitch q k src]
  by_cases z : n = 0
  · subst n
    obtain ⟨cut,pins⟩ := skip (h:=h.toExecution) (r:=shift k q) ok.cut op rfl
    rw [Nat.mul_zero,Nat.add_zero]
    exact ⟨ok.normal,cut,ok.idle.last (pins.trans (ok.idle t (by omega) (by omega)))⟩
  have run := stream (h:=h.toExecution) (r:=shift k q) ok.cut op (by omega) rfl rfl rfl
  refine ⟨ok.normal,run.tail,ok.idle.join (Sensor.Shows.last ?_ run.last)⟩
  intro i lo hi
  rw [run.point lo hi]
  unfold level
  split <;> rfl

end Pinwheel.Collective.SingleBus
