import Pinwheel.Collective.SensorBorder

/-! DRIVE_WAIT tests the wire two clocks before the polling state.
Keep only enough credit to reach the nominated hit. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady
open Pipeline (Execution ticking sampling)

def Credit (q : WaitLimit) (k : BitVec 8) (d : Nat) :=
  q = .unbounded ∨ d ≤ k.toNat

structure Poll (h : Device a p) (j : BitVec 7) (n : Nat) (b : Book)
    (z : Pins) (g : Guard) (t u : Nat) : Prop where
  phase : (h.state (t+2)).phase = .waiting
  pc : (h.state (t+2)).pc = j
  op : (h.state (t+2)).current = .driveWait z g
  remaining : (h.state (t+2)).remaining.toNat = n
  book : Holds (h.state (t+2)) b
  drive : (h.state (t+2)).pins = z
  left : Credit g.limit (h.state (t+2)).countdown (u-t)

def reads (h : Device a p) (g : Guard) (t : Nat) := g.matches (h.input t).rawInputs

variable {a t u n i k : Nat} {p : Program} {s : State a} {h : Device a p}
  {j : BitVec 7} {xs : List Bool} {b : Book} {z : Pins} {g : Guard}

theorem Credit.spend {q : WaitLimit} {c : BitVec 8}
    (e : Credit q c (u-t)) (lt : t < u) :
    q.expires c = false ∧ Credit q (q.poll c) (u-(t+1)) := by
  cases q
  · exact ⟨rfl,Or.inl rfl⟩
  have room := e.resolve_left (by simp)
  have nz : c ≠ 0#8 := by
    intro zero
    simp [zero] at room
    omega
  have sub := BitVec.toNat_sub_of_le (x:=c) (y:=1#8) (by change 1 ≤ c.toNat; omega)
  change (c-1#8).toNat = c.toNat - 1 at sub
  refine ⟨by simp [WaitLimit.expires,nz], Or.inr ?_⟩
  change u-(t+1) ≤ (c-1#8).toNat
  omega

theorem Poll.ready (ok : Poll h j n b z g t u) :
    (h.state (t+2)).waitReady = reads h g t := by
  simp [State.waitReady,ok.op,Instruction.guard,reads,sampling h.toExecution]

theorem Poll.miss (ok : Poll h j n b z g t u) (before : t < u)
    (miss : reads h g t = false) : Poll h j n b z g (t+1) u := by
  obtain ⟨safe,left⟩ := ok.left.spend before
  have go := h.go (t:=t+2) (by simp [ok.phase,Phase.busy])
  have no := ok.ready.trans miss
  have keep := ok.book.keep go (by simp [State.timedOut,no,ok.op,Instruction.guard,safe])
    (by simp [State.captures,ok.op,Instruction.isStream])
  refine ⟨?_,?_,?_,?_,keep,?_,?_⟩
  all_goals simp [go,clock,engine,ok.phase,ok.pc,no,ok.op,ok.remaining,ok.drive,Instruction.guard,safe,left]

theorem Poll.hit (ok : Poll h j n b z g t u) (hit : reads h g t = true) :
    Cut (h.state (t+3)) (j+1) n b ∧ (h.state (t+3)).pins = z := by
  have go := h.go (t:=t+2) (by simp [ok.phase,Phase.busy])
  have yes := ok.ready.trans hit
  have keep := ok.book.keep go (by simp [State.timedOut,yes])
    (by simp [State.captures,ok.op,Instruction.isStream])
  refine ⟨⟨?_,?_,?_,keep⟩,?_⟩
  all_goals simp [go,clock,engine,ok.phase,ok.pc,yes,ok.op,ok.remaining,ok.drive,Instruction.isStream]

theorem Poll.until (ok : Poll h j n b z g t u) (le : t ≤ u)
    (miss : ∀ i, t ≤ i → i < u → reads h g i = false) :
    Poll h j n b z g u u ∧ Shows h z (t+2) (u+3) := by
  suffices step : ∀ v, t ≤ v → v ≤ u → Poll h j n b z g v u ∧ Shows h z (t+2) (v+3) from
    step u le (Nat.le_refl u)
  intro v lo hi
  induction lo
  · exact ⟨ok,fun k l r => by rw [show k=t+2 by omega]; exact ok.drive⟩
  rename_i v lo ih
  obtain ⟨before,drive⟩ := ih (by omega)
  have now := before.miss hi (miss v lo hi)
  exact ⟨now,drive.last now.drive⟩

theorem Cut.wait (ok : Cut (h.state (t+1)) j n b)
    (row : p.fetch j.toNat = some (.driveWait z g))
    (le : t ≤ u) (budget : Credit g.limit g.limit.initialCountdown (u-t))
    (miss : ∀ i, t ≤ i → i < u → reads h g i = false)
    (hit : reads h g u = true) :
    Cut (h.state (u+3)) (j+1) n b ∧ Shows h z (t+2) (u+4) := by
  have go := h.go (t:=t+1) (by simp [ok.phase,Phase.busy])
  have keep := ok.book.keep go (by simp [State.timedOut,ok.phase]) (by simp [State.captures,ok.phase])
  have begin : Poll h j n b z g t u := by
    refine ⟨?_,?_,?_,?_,keep,?_,?_⟩
    all_goals simp [go,clock,engine,ok.phase,ok.pc,ok.remaining,row,budget]
  obtain ⟨last,drive⟩ := begin.until le miss
  exact ⟨(last.hit hit).1,drive.last (last.hit hit).2⟩

def high (q : WaitLimit := .unbounded) : Guard := ⟨1,1,q⟩

def low : Guard := {mask := 1}

theorem rising (h : Device a p) (t : Nat) (q : WaitLimit) :
    reads h (high q) t = raw h t := by
  exact (by decide +kernel : ∀ x : BitVec 2, (high .unbounded).matches x = x[0]) _

theorem falling (h : Device a p) (t : Nat) :
    reads h low t = !raw h t := by
  exact (by decide +kernel : ∀ x : BitVec 2, low.matches x = !x[0]) _

end Pinwheel.Collective.Sensor
