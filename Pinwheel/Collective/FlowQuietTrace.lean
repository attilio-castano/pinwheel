import Pinwheel.Collective.FlowQuietClosed

/-! The first contacts can be read from the connected raw
inputs alone. Interpret the two addresses using the same least
solutions as the editable Flow source. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open CellRun
open Return

variable (d : Setup) (l : Board) {t : Nat}

open Line

def matchGap (l : Board) (s : History) (t : Nat) :=
  find.test.matches (sensed l s .gap t) = true

def matchRead (l : Board) (s : History) (t : Nat) :=
  reader.test.matches (sensed l s .rx t) = true

variable {d l} {s : History}

theorem Result.contacts (r : Result d l s) :
    Hit (matchGap l s) 292 219 (vacancyTime d l) ∧
    Hit (matchRead l s) 302 250 (receiveTime d l) ∧
    (sensed l s .rx (receiveTime d l))[1] = answer d l := by
  have eq := signal_eq d l s r.pins
  have v : matchGap l s = vacancy (route d l) d.a d.b := by
    funext t
    apply propext
    rw [matchGap,lines,eq,pinsIn,emptyPair,ticksAt,grants,vacancy,not_or]
  have u : matchRead l s = race (delays l) d.book (selected d l) (vacancyTime d l) := by
    funext t
    apply propext
    rw [matchRead,lines,eq,pinsIn,takePair,raceAt]
  rw [v,u]
  have win := (Quiet.read (a:=d.a) (b:=d.b) (delays l) d.book (route d l)).1
  refine ⟨Quiet.gap _,win,Bool.eq_iff_iff.mpr ?_⟩
  rw [lines,eq,pinsIn,valuePair,questionAt (t:=receiveTime d l) d l win.starts]
  exact sample _ _ _ _ _ _ _

theorem Result.interpret (r : Result d l s) (book : d.book.length = 7) :
    let j := (decode (receiveTime d l)).1
    let k := (decode (receiveTime d l)).2
    Least ((route d l).vacant d.a d.b) j ∧
    Least (Return.ask ((route d l).vacant d.a d.b) Six.crews (d.book.map Six.names)) k ∧
    (s 580 .rx).rx.Contents [Comparison.bit (d.mask.val.testBit k)] := by
  rw [r.address]
  have le := r.deadline
  have found := (route d l).found (a:=d.a) (b:=d.b)
  have lim : selected d l < d.book.length := by
    rw [book]
    exact Nat.lt_succ_of_le found.1
  exact ⟨found.2,(Search.selected lim found.2).2,r.retained _ (by omega)⟩

structure RunToService (d : Setup) (l : Board) (host : Script) (s : History) : Prop where
  first : s 0 = fun _ => freshState
  next : ∀ t < 580, advances d l host s t
  runtime : ∀ i t, t < 580 → (host i t).Runtime
  cmd : ∀ i t, t < 580 → (host i t).command = if t=90 then 3 else 0
  generation : ∀ i, (host i 90).expectedGeneration = 1
  amount : ∀ i, (host i 90).startCount.toNat = count d i
  quiet : ∀ i t, t < 580 → (host i t).txPush = false ∧ (host i t).rxPop = false

variable {host : Script}

theorem RunToService.extend (u : RunToService d l host s) :
    ∃ v, Result d l v ∧ ∀ t ≤ 580, s t = v t := by
  let g : Script := fun i t => if t<580 then host i t else once d i t
  have z : Launched d g := by
    refine ⟨?_,?_,u.generation,u.amount,?_⟩
    · intro i t
      unfold g
      split
      · exact u.runtime i t (by assumption)
      exact (single d).runtime i t
    · intro i t
      unfold g
      split
      · exact u.cmd i t (by assumption)
      rfl
    intro i t
    unfold g
    split
    · exact u.quiet i t (by assumption)
    exact (single d).quiet i t
  refine ⟨_,proves z l,?_⟩
  intro t le
  apply agrees (connects z l) u.first
  intro j hi i
  unfold feed g
  rw [if_pos (show j < 580 by omega)]
  exact u.next j (by omega) i

theorem RunToService.export (u : RunToService d l host s) :
    (s 580 .rx).rx.Contents [Comparison.bit (answer d l)] ∧
    ∀ i, (s 580 i).phase = .completed ∧ (s 580 i).pins = {} := by
  obtain ⟨_,r,h⟩ := u.extend
  rw [h 580 (by decide)]
  have := r.deadline
  exact ⟨r.retained _ (by omega),r.complete _ (Nat.le_refl _)⟩

end Machine

end Pinwheel.Collective.Flow.Quiet
