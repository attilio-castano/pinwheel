import Pinwheel.Collective.SingleBusPages

/-! The five short pulses, the table and the sampler. Establish exactly
what they consume and produce under the proposed bus history. -/
namespace Pinwheel.Collective.SingleBus

open Program.StreamingReady

def stop (x : Address) (b : Board) (i : Port) : Nat :=
  if i.val < 5 then lead x b i + 4 else
  if i.val = 5 then origin x b + 895 else sample x b + 4

def saved (f : Table) (x : Address) (b : Board) (i : Port) : Sensor.Book :=
  if i = 6 then .queued [f (boardBit b x)] else .collecting []

structure Given (h : Sensor.Device a p) (f : Table) (x : Address) (b : Board) (i : Port) : Prop
    extends Loaded h (source f i) (count x i) where
  raw : ∀ u, Sensor.raw h u = line b (intent f x b) i u

variable {a : Nat} {p : Program} {h : Sensor.Device a p}
  {f : Table} {x : Address} {b : Board} {i : Port} {j : BitVec 7}

theorem wings : ∀ k : Port, k.val < 5 → endAt k ≤ arm k + 232 := by
  decide +kernel

theorem Given.listen (z : Given h f x b i) (k : Port) (src : k.val < 5)
    (ok : Silent h (arm k+1) j (count x i)) (op : p.fetch j.toNat = some waitLow) :
    Silent h (contact x b k i+3) (j+1) (count x i) := by
  have sep := separate x b k i (by omega)
  have room := wings k src
  have lo : arm k ≤ contact x b k i := Nat.le_trans sep.1 (Nat.le_add_right _ _)
  exact ok.wait op lo (by omega) (fun u l r => (z.raw u).trans (first f x b k i src l r))

theorem sent {t : Nat} (src : i.val < 5) (sentAt : t = lead x b i)
    (run : Report h.state (pulse t) (t+4) (.collecting [])) :
    Report h.state (intent f x b i) (stop x b i) (saved f x b i) := by
  have neq : i ≠ 6 := by intro e; subst i; contradiction
  simpa only [intent,saved,stop,if_pos src,if_neg neq,sentAt] using run

theorem Given.event0 (z : Given h f x b 0) :
    Report h.state (intent f x b 0) (stop x b 0) (saved f x b 0) := by
  have moved := z.silent.delay 0 (by decide) (z.atRow rfl)
  have out := moved.fire (d:=163) (by decide) (by decide) (z.atRow rfl) (z.atRow rfl) z.idle
  refine sent (h:=h) (by decide) ?_ out
  simp [lead,count,digit]
  omega

theorem Given.event1 (z : Given h f x b 1) :
    Report h.state (intent f x b 1) (stop x b 1) (saved f x b 1) := by
  have pause := z.silent.pause (w:=166) (z.atRow rfl) (by decide) (by decide)
  have heard := z.listen 0 (by decide) pause (z.atRow rfl)
  have moved := heard.delay 1 (by decide) (z.atRow rfl)
  have out := moved.fire (d:=19) (by decide) (by decide) (z.atRow rfl) (z.atRow rfl) z.idle
  refine sent (h:=h) (by decide) ?_ out
  have sum : x.val % 4 = x.val % 2 + 2*digit x 1 := steps x 1
  simp [contact,lead,count]
  omega

theorem Given.event2 (z : Given h f x b 2) :
    Report h.state (intent f x b 2) (stop x b 2) (saved f x b 2) := by
  have pause := z.silent.pause (w:=190) (z.atRow rfl) (by decide) (by decide)
  have heard := z.listen 1 (by decide) pause (z.atRow rfl)
  have moved := heard.delay 2 (by decide) (z.atRow rfl)
  have out := moved.fire (d:=51) (by decide) (by decide) (z.atRow rfl) (z.atRow rfl) z.idle
  refine sent (h:=h) (by decide) ?_ out
  have sum : x.val % 8 = x.val % 4 + 4*digit x 2 := steps x 2
  simp [contact,lead,count]
  omega

theorem Given.event3 (z : Given h f x b 3) :
    Report h.state (intent f x b 3) (stop x b 3) (saved f x b 3) := by
  have pause := z.silent.pause (w:=246) (z.atRow rfl) (by decide) (by decide)
  have heard := z.listen 2 (by decide) pause (z.atRow rfl)
  have moved := heard.delay 3 (by decide) (z.atRow rfl)
  have out := moved.fire (d:=107) (by decide) (by decide) (z.atRow rfl) (z.atRow rfl) z.idle
  refine sent (h:=h) (by decide) ?_ out
  have sum : x.val % 16 = x.val % 8 + 8*digit x 3 := steps x 3
  simp [contact,lead,count,show (3 : Port).val = 3 from rfl]
  omega

theorem Given.event4 (z : Given h f x b 4) :
    Report h.state (intent f x b 4) (stop x b 4) (saved f x b 4) := by
  have pause := z.silent.pause (w:=416) (z.atRow rfl) (by decide) (by decide)
  have moved := pause.delay 4 (by decide) (z.atRow rfl)
  have out := moved.fire (d:=163) (by decide) (by decide) (z.atRow rfl) (z.atRow rfl) z.idle
  refine sent (h:=h) (by decide) ?_ out
  change 507+1+224*digit x 4+1+163 =
    672 + 224*digit x 4
  omega

theorem Given.table (z : Given h f x b 5) :
    Report h.state (intent f x b 5) (stop x b 5) (saved f x b 5) := by
  have pause := z.silent.pause (w:=358) (z.atRow rfl) (by decide) (by decide)
  have heard := z.listen 3 (by decide) pause (z.atRow rfl)
  have moved := heard.delay 5 (by decide) (z.atRow rfl)
  have out := z.playAll (moved.pause (w:=451) (z.atRow rfl) (by decide) (by decide))
  have e : contact x b 3 5+3+1+14 * 2^(5 : Port).val * count x 5+451+1 = origin x b := by
    change (448 + 14*(x.val%16) + b.lag 0 1 + b.lag 1 2 + b.lag 2 3 + b.lag 3 5)+3+1+448*digit x 5+451+1 = _
    unfold origin packed Board.path
    omega
  rw [e] at out
  exact out

theorem Given.reader (z : Given h f x b 6) :
    Report h.state (intent f x b 6) (stop x b 6) (saved f x b 6) := by
  have start := z.silent.pause (w:=291) (z.atRow rfl) (by decide) (by decide)
  have pause := start.pause (w:=291) (z.atRow rfl) (by decide) (by decide)
  have heard := z.listen 4 (by decide) pause (z.atRow rfl)
  have a1 := heard.pause (w:=448) (z.atRow rfl) (by decide) (by decide)
  have a2 := a1.pause (w:=448) (z.atRow rfl) (by decide) (by decide)
  have out := Silent.read a2 (z.atRow rfl) (z.atRow rfl) z.idle
  rw [show contact x b 4 6+3+448+448+1 = sample x b from rfl,z.raw,lookup] at out
  exact out

theorem Given.result (z : Given h f x b i) :
    Report h.state (intent f x b i) (stop x b i) (saved f x b i) := by
  rcases cases7 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact z.reader | exact z.table | exact z.event0 | exact z.event1 |
    exact z.event2 | exact z.event3 | exact z.event4

theorem reader_stop (x : Address) (b : Board) :
    stop x b 6 ≤ 1803 ∧ (b.good → stop x b 6 ≤ 1802) := by
  have e : digit x 4 < 2 := Nat.mod_lt _ (by decide)
  have lag : b.lag 4 6 ≤ 3 := b.bound 4 6
  change marker x + b.lag 4 6 + 900 + 4 ≤ 1803 ∧
    (b.good → marker x + b.lag 4 6 + 900 + 4 ≤ 1802)
  unfold marker Board.good
  omega

theorem deadline (x : Address) (b : Board) (i : Port) : stop x b i ≤ 2465 := by
  by_cases src : i.val < 5
  · have small : ∀ j : Port, j.val < 5 → endAt j ≤ 904 := by decide +kernel
    have late := (separate x b i 0 (by omega)).2
    rw [length,if_pos src] at late
    unfold contact at late
    rw [stop,if_pos src]
    exact Nat.le_trans (by omega) (Nat.le_trans (small i src) (by decide))
  by_cases table : i.val = 5
  · rw [stop,if_neg src,if_pos table]
    have p := (address x).1
    have path := b.room.1
    unfold origin
    omega
  have last : i = 6 := Fin.ext (by change i.val = 6; omega)
  rw [last]
  exact Nat.le_trans (reader_stop x b).1 (by decide)

end Pinwheel.Collective.SingleBus
