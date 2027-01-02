import Pinwheel.Collective.SingleBusPages
import Pinwheel.Collective.SingleBusSupport

/-! The five short pulses, the table and the sampler. Establish exactly
what they consume and produce under the proposed bus history. -/
namespace Pinwheel.Collective.SingleBus

open Program.StreamingReady

def stop (x : Address) (b : Board) (i : Port) (q : Pitch := .plain) : Nat :=
  if i.val < 5 then lead x b i q + 4 else
  if i.val = 5 then origin x b q + (q.size-1) else sample x b q + 4

def saved (f : Table) (x : Address) (b : Board) (i : Port) (q : Pitch) : Sensor.Book :=
  if i = 6 then .queued [f (boardBit b x q)] else .collecting []

structure Given (h : Sensor.Device a p) (f : Table) (x : Address) (b : Board) (i : Port) (q : Pitch) : Prop
    extends Loaded h (source f i q) (count x i) where
  reads : Reads f x b q i (Sensor.raw h)

variable {a : Nat} {p : Program} {h : Sensor.Device a p}
  {q : Pitch} {f : Table} {x : Address} {b : Board} {i : Port} {j : BitVec 7}

theorem wings (q : Pitch) : ∀ k : Port, k.val < 5 → endAt k q ≤ arm k q + 240 := by
  cases q <;> decide +kernel

theorem Given.listen (z : Given h f x b i q) (k : Port) (src : k.val < 5)
    (dst : receiver k = i) (ok : Silent h (arm k q+1) j (count x i)) (op : p.fetch j.toNat = some waitLow) :
    Silent h (contact x b k i q+3) (j+1) (count x i) := by
  have sep := separate x b k i q (by omega)
  have room := wings q k src
  have lo : arm k q ≤ contact x b k i q := Nat.le_trans sep.1 (Nat.le_add_right _ _)
  exact ok.wait op lo (by omega) (z.reads.waitFor k src dst)

theorem sent {t : Nat} (src : i.val < 5) (sentAt : t = lead x b i q)
    (run : Report h.state (pulse t) (t+4) (.collecting [])) :
    Report h.state (intent f x b q i) (stop x b i q) (saved f x b i q) := by
  have neq : i ≠ 6 := by intro e; subst i; contradiction
  simpa only [intent,saved,stop,if_pos src,if_neg neq,sentAt] using run

theorem Given.event0 (z : Given h f x b 0 q) :
    Report h.state (intent f x b q 0) (stop x b 0 q) (saved f x b 0 q) := by
  have moved := z.silent.delay 0 q (by decide) (z.atRow rfl)
  have out := moved.fire (d:=163) (by decide) (by decide) (z.atRow rfl) (z.atRow rfl) z.idle
  refine sent (h:=h) (by decide) ?_ out
  have sum : q.pos (x.val % 2) = q.pos (x.val % 1) + q.move 0 * digit x 0 := steps q x 0
  simp [lead,count,Pitch.pos,Nat.mod_one] at sum ⊢
  omega

theorem Given.event1 (z : Given h f x b 1 q) :
    Report h.state (intent f x b q 1) (stop x b 1 q) (saved f x b 1 q) := by
  have pause := z.silent.pause (w:=166) (z.atRow rfl) (by decide) (by decide)
  have heard := z.listen 0 (by decide) rfl pause (z.atRow rfl)
  have moved := heard.delay 1 q (by decide) (z.atRow rfl)
  have out := moved.fire (d:=19) (by decide) (by decide) (z.atRow rfl) (z.atRow rfl) z.idle
  refine sent (h:=h) (by decide) ?_ out
  have sum : q.pos (x.val % 4) = q.pos (x.val % 2) + q.move 1 * digit x 1 := steps q x 1
  simp [contact,lead,count]
  omega

theorem Given.event2 (z : Given h f x b 2 q) :
    Report h.state (intent f x b q 2) (stop x b 2 q) (saved f x b 2 q) := by
  have pause := z.silent.pause (w:=190) (z.atRow rfl) (by decide) (by decide)
  have heard := z.listen 1 (by decide) rfl pause (z.atRow rfl)
  have moved := heard.delay 2 q (by decide) (z.atRow rfl)
  have out := moved.fire (d:=51) (by decide) (by decide) (z.atRow rfl) (z.atRow rfl) z.idle
  refine sent (h:=h) (by decide) ?_ out
  have sum : q.pos (x.val % 8) = q.pos (x.val % 4) + q.move 2 * digit x 2 := steps q x 2
  simp [contact,lead,count]
  omega

theorem Given.event3 (z : Given h f x b 3 q) :
    Report h.state (intent f x b q 3) (stop x b 3 q) (saved f x b 3 q) := by
  have pause := z.silent.pause (w:=246) (z.atRow rfl) (by decide) (by decide)
  have heard := z.listen 2 (by decide) rfl pause (z.atRow rfl)
  have moved := heard.delay 3 q (by decide) (z.atRow rfl)
  have out := moved.fire (d:=107) (by decide) (by decide) (z.atRow rfl) (z.atRow rfl) z.idle
  refine sent (h:=h) (by decide) ?_ out
  have sum : q.pos (x.val % 16) = q.pos (x.val % 8) + q.move 3 * digit x 3 := steps q x 3
  simp [contact,lead,count,show (3 : Port).val = 3 from rfl]
  omega

theorem Given.event4 (z : Given h f x b 4 q) :
    Report h.state (intent f x b q 4) (stop x b 4 q) (saved f x b 4 q) := by
  have pause := z.silent.pause (w:=q.mark-256) (z.atRow rfl) (by cases q <;> decide) (by cases q <;> decide)
  have moved := pause.delay 4 q (by decide) (z.atRow rfl)
  have out := moved.fire (d:=163) (by decide) (by decide) (z.atRow rfl) (z.atRow rfl) z.idle
  refine sent (h:=h) (by decide) ?_ out
  change 91+(q.mark-256)+1+q.move 4*digit x 4+1+163 = q.mark + q.move 4*digit x 4
  have lo : 256 ≤ q.mark := by cases q <;> decide
  omega

theorem Given.table (z : Given h f x b 5 q) :
    Report h.state (intent f x b q 5) (stop x b 5 q) (saved f x b 5 q) := by
  have pause := z.silent.pause (w:=358) (z.atRow rfl) (by decide) (by decide)
  have heard := z.listen 3 (by decide) rfl pause (z.atRow rfl)
  have moved := heard.delay 5 q (by decide) (z.atRow rfl)
  have out := z.playAll (moved.pause (w:=q.beginAt-453) (z.atRow rfl) (by cases q <;> decide) (by cases q <;> decide))
  have e : contact x b 3 5 q+3+1+q.move (5 : Port).val * count x 5+(q.beginAt-453)+1 = origin x b q := by
    have add : ∀ y : Address, q.pos (packed y) = q.pos (y.val % 16) + q.move 5 * digit y 5 := by
      cases q <;> decide +kernel
    have lo : 453 ≤ q.beginAt := by cases q <;> decide
    change (448 + q.pos (x.val%16) + b.lag 0 1 + b.lag 1 2 + b.lag 2 3 + b.lag 3 5)+3+1+
      q.move 5*digit x 5+(q.beginAt-453)+1 = _
    rw [origin,add,Board.path]
    omega
  rw [e] at out
  exact out

theorem Given.reader (z : Given h f x b 6 q) :
    Report h.state (intent f x b q 6) (stop x b 6 q) (saved f x b 6 q) := by
  have start := z.silent.pause (w:=q.before) (z.atRow rfl) (by cases q <;> decide) (by cases q <;> decide)
  have pause := start.pause (w:=q.before) (z.atRow rfl) (by cases q <;> decide) (by cases q <;> decide)
  rw [show 91+q.before+q.before = arm 4 q+1 by cases q <;> rfl] at pause
  have heard := z.listen 4 (by decide) rfl pause (z.atRow rfl)
  have a1 := heard.pause (w:=q.early) (z.atRow rfl) (by cases q <;> decide) (by cases q <;> decide)
  have a2 := a1.pause (w:=q.late) (z.atRow rfl) (by cases q <;> decide) (by cases q <;> decide)
  have out := Silent.read a2 (z.atRow rfl) (z.atRow rfl) z.idle
  rw [show contact x b 4 6 q+3+q.early+q.late+1 = sample x b q by
    cases q <;> rfl,z.reads.value rfl] at out
  exact out

theorem Given.result (z : Given h f x b i q) :
    Report h.state (intent f x b q i) (stop x b i q) (saved f x b i q) := by
  rcases cases7 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact z.reader | exact z.table | exact z.event0 | exact z.event1 |
    exact z.event2 | exact z.event3 | exact z.event4

def Pitch.rxBy (q : Pitch) := q.mark + q.move 4 + q.listen + 8
def Pitch.doneBy (q : Pitch) := q.beginAt + q.pos 47 + 8 + q.size

theorem reader_stop (x : Address) (b : Board) (q : Pitch) :
    stop x b 6 q < q.rxBy ∧ (b.good → stop x b 6 q + 1 < q.rxBy) := by
  have e : digit x 4 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have lag : b.lag 4 6 ≤ 3 := b.bound 4 6
  have delay := Nat.mul_le_mul_left (q.move 4) e
  rw [Nat.mul_one] at delay
  change sample x b q + 4 < q.rxBy ∧ (b.good → sample x b q + 4 + 1 < q.rxBy)
  unfold sample marker Board.good Pitch.rxBy
  omega

theorem deadlines (q : Pitch) : q.rxBy ≤ q.doneBy ∧ q.doneBy ≤ q.release := by
  cases q <;> decide

theorem deadline (x : Address) (b : Board) (i : Port) (q : Pitch) : stop x b i q < q.doneBy := by
  by_cases src : i.val < 5
  · have small : ∀ j : Port, j.val < 5 → endAt j q < q.doneBy := by cases q <;> decide +kernel
    have late := (separate x b i 0 q (by omega)).2
    rw [length,if_pos src] at late
    unfold contact at late
    rw [stop,if_pos src]
    exact Nat.lt_of_le_of_lt (by omega) (small i src)
  by_cases table : i.val = 5
  · rw [stop,if_neg src,if_pos table]
    have maxPos : ∀ y : Address, q.pos (packed y) ≤ q.pos 47 := by cases q <;> decide +kernel
    have p := maxPos x
    have len : 0 < q.size := by cases q <;> decide
    have path := b.room.1
    unfold origin Pitch.doneBy
    omega
  have last : i = 6 := Fin.ext (by change i.val = 6; omega)
  rw [last]
  exact Nat.lt_of_lt_of_le (reader_stop x b q).1 (deadlines q).1

end Pinwheel.Collective.SingleBus
