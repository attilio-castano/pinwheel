import Pinwheel.Collective.FlowQuietEquivalent

/-! A single late adversary to timing. Neither the decoder nor the
source program uses the hidden result. Read only the final bit in each
of three independent trials. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open CellRun
open Return

namespace B2

def common : Board := ordinary fun _ _ => 2

def slip (extra : Fin 2) : Board :=
  {common with blockers := fun i j =>
    if i = (.jobB 1,1) ∧ j = .jobB 2 then .outside extra else .within 2}

/-- Finite ports indexed modulo six, as in the route table. -/
def atB (v : Dial) (j : Nat) := if Fin.ofNat 6 j = 2 then v else {}

def set (d : Desk) (v : Dial) : Setup :=
  {toDesk := d, bRule := atB v}

variable (d : Desk) (extra : Fin 2) (p : Probe)

theorem repaired : restore (slip extra) = common := by
  suffices h : (restore (slip extra)).blockers = common.blockers by
    exact congrArg (Board.mk common.usual) h
  funext i j
  simp only [restore,slip]
  split <;> rfl

theorem bRule :
    (edit (set d ⟨0,p⟩) (slip extra)).bRule = atB ⟨0,.ignore⟩ := by
  funext j
  simp only [edit,Route.cut,Route.date,route,Route.right,set,atB,slip]
  by_cases h : Fin.ofNat 6 j = 2
  · have prev : Fin.ofNat 6 (j-1) = 1 := by
      simp [Fin.ext_iff] at h ⊢
      omega
    simp [h,Dial.atSlot,prev,Arrival.live]
  simp [h,Dial.atSlot,Arrival.live]

theorem rewrite :
    edit (set d ⟨0,p⟩) (slip extra) = set d ⟨0,.ignore⟩ := by
  have left : (edit (set d ⟨0,p⟩) (slip extra)).aRule = (standard d).aRule := by
    funext j
    simp [edit,Route.cut,route,Route.left,set,standard,slip,Arrival.live]
  exact (congrArg (fun a => Setup.mk d a _) left).trans
    (congrArg (Setup.mk d (standard d).aRule) (bRule d extra p))

theorem defaultSetting : set d {} = standard d := by
  suffices h : atB {} = fun _ => {} from congrArg (Setup.mk d (fun _ => {})) h
  funext j
  simp [atB]

theorem same {s v : History}
    (a : Connected (set d ⟨0,p⟩) (slip extra) (once (set d ⟨0,p⟩)) s)
    (b : Connected (set d ⟨0,.ignore⟩) common (once (set d ⟨0,.ignore⟩)) v) :
    (∀ t i, (v t i).pins = (s t i).pins) ∧
    (s 580 .rx).rx.Contents [Comparison.bit (answer (set d ⟨0,.ignore⟩) common)] ∧
    (v 580 .rx).rx.Contents [Comparison.bit (answer (set d ⟨0,p⟩) (slip extra))] := by
  have eq := equivalent _ _ (v:=v) a
  rw [rewrite,repaired] at eq
  exact eq b

theorem inRange (l : Lags) (z : Setup) : answer z (ordinary l) = answer z common := by
  rfl

inductive Rule where
  | avoid1 | needs1 | free | avoid0 | needs0
  deriving DecidableEq, Repr

def program : Rule → Dial
  | .avoid1 => ⟨0,.grant⟩
  | .needs1 => ⟨0,.skip⟩
  | .free   => ⟨0,.ignore⟩
  | .avoid0 => ⟨1,.grant⟩
  | .needs0 => ⟨1,.skip⟩

def ask (b : Nat) (r : Rule) :=
  set ⟨3,b,Edit.rows,2⟩ (program r)

def decodeBits : Bool → Bool → Bool → Option Rule
  | false, true, false => some .avoid1
  | true, false, false => some .needs1
  | false, false, false => some .free
  | false, false, true => some .avoid0
  | true, true, false => some .needs0
  | _, _, _ => none

theorem identify (r : Rule) (u v w : Lags) :
    decodeBits (answer (ask 4 r) u) (answer (ask 6 r) v) (answer (ask 7 r) w) = some r := by
  change decodeBits (answer (ask 4 r) common) (answer (ask 6 r) common)
    (answer (ask 7 r) common) = _
  cases r <;> decide +kernel

theorem bitAt {z : Setup} {l : Board} {s : History}
    (h : Connected z l (once z) s) :
    (s 580 .rx).rx.Contents [Comparison.bit (answer z l)] := by
  obtain ⟨_,_,facts,agree⟩ := solve z l
  have le := facts.deadline
  rw [agree s h]
  exact facts.retained _ (by omega)

theorem three {r : Rule} {u v w : Lags} {a b c : History}
    (s : Connected (ask 4 r) u (once (ask 4 r)) a)
    (t : Connected (ask 6 r) v (once (ask 6 r)) b)
    (z : Connected (ask 7 r) w (once (ask 7 r)) c) :
    ∃ x y k, (a 580 .rx).rx.Contents [Comparison.bit x] ∧
      (b 580 .rx).rx.Contents [Comparison.bit y] ∧
      (c 580 .rx).rx.Contents [Comparison.bit k] ∧ decodeBits x y k = some r := by
  exact ⟨_,_,_,bitAt s,bitAt t,bitAt z,identify r u v w⟩

end B2

end Machine

end Pinwheel.Collective.Flow.Quiet
