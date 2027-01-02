import Pinwheel.Collective.FlowQuietRun

/-! Close all 56 paths at once. The predicted schedule is a proof
witness, absent from the step equation. Causality supplies uniqueness. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open CellRun
open Return

variable (d : Setup) (l : Board) {t : Nat}

def advances (d : Setup) (l : Board) (host : Script) (s : History) (t : Nat) :=
  ∀ i, s (t+1) i = Program.StreamingReady.step (chip d i)
    (feed host i t (sensed l s i t)) (s t i)

structure Connected (d : Setup) (l : Board) (host : Script) (s : History) : Prop where
  first : s 0 = fun _ => freshState
  next : ∀ t, advances d l host s t

structure Result (s : History) : Prop where
  pins : ∀ t i, Shows (s t i).pins ((output d l i).1 t) ((output d l i).2 t)
  deadline : receiveTime d l ≤ 549
  address : decode (receiveTime d l) = (selected d l,winner d l)
  event : (s (receiveTime d l+2) .rx).rxEvent = [answer d l]
  retained : ∀ t ≥ receiveTime d l+3, (s t .rx).rx.Contents [Comparison.bit (answer d l)]
  complete : ∀ t ≥ 580, ∀ i, (s t i).phase = .completed ∧ (s t i).pins = {}

noncomputable def solution (host : Script) : History :=
  fun t i => play d host i (pinsIn l (expected d l) i) t

variable {host : Script} {d l} {s v : History}

theorem proves (z : Launched d host) (l : Board) : Result d l (solution d l host) := by
  let e := fun i => trial z i (pinsIn l (expected d l) i)
  have loaded (i : Role) : Loaded (e i) (source d i) (count d i) := ready z _
  have sends (i : Role) := role d l i (loaded i) (fun _ => rfl)
  have rec0 := (readAt d l (loaded .rx) (fun _ => rfl)).2
  obtain ⟨exactTime,le⟩ := tableTime d l
  refine ⟨fun t i => (sends i).pins t,le,exactTime,rec0.1,?_,?_⟩
  · intro u hu
    apply rec0.2.2.2.2 u hu
    intro i lo _
    have first : 302 ≤ receiveTime d l :=
      (Quiet.read (a:=d.a) (b:=d.b) (delays l) d.book (route d l)).1.starts
    exact ⟨(z.cmd .rx i).trans (if_neg (by omega)),(z.quiet .rx i).2⟩
  intro t ht i
  obtain ⟨u,hi,b⟩ := (sends i).endTime
  exact stable z _ b (by omega)

theorem connects (z : Launched d host) (l : Board) :
    Connected d l host (solution d l host) := by
  refine ⟨rfl,?_⟩
  intro t i
  rw [lines,signal_eq d l _ (proves z l).pins]
  rfl

theorem agrees (a : Connected d l host s) (start : v 0 = s 0)
    (y : ∀ u < t, advances d l host v u) : v t = s t := by
  induction t using Nat.strongRecOn
  rename_i t ih
  cases t
  · exact start
  rename_i t
  have same (u : Nat) (hu : u ≤ t) := ih u (by omega) (fun b hb => y b (by omega))
  funext i
  rw [y _ (by omega),a.next,agree l v i s same,same t (Nat.le_refl _)]

theorem unique (a : Connected d l host s) (b : Connected d l host v) : v=s := by
  funext t
  exact agrees a (b.first.trans a.first.symm) (fun u _ => b.next u)

theorem solve (d : Setup) (l : Board) :
    ∃ s, Connected d l (once d) s ∧ Result d l s ∧
      ∀ v, Connected d l (once d) v → v = s := by
  have z := single d
  exact ⟨_,connects z l,proves z l,fun _ => unique (connects z l)⟩

end Machine

end Pinwheel.Collective.Flow.Quiet
