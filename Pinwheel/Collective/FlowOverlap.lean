import Pinwheel.Collective.FlowProgram

/-! A single question has a compressed waveform. Negative answers must also
speak, and some site must still be present for renewal in every data slot. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {u : Inhibit.Command ι} {s : Inhibit.States ι}
  {w : List (Inhibit.Command ι)}

def ballot (u : Inhibit.Command ι) : Action ι :=
  ⟨fun i => if !u.data then .silent else if Inhibit.speaks u i then .left else .right,
   fun i => ⟨u.drop i,false⟩, if u.data then full else empty⟩

def liftPool (s : Inhibit.States ι) : Pool ι := fun i => compact (s i)

def Covered (g : List ι) (s : Inhibit.States ι) : List (Inhibit.Command ι) → Prop
  | [] => True
  | u::w => Inhibit.present g u s = u.data ∧ Covered g (Inhibit.next g u s) w

def common (r : Report ι) :=
  (r.finish,r.words.map Pair.left,r.offers,r.holds)

def compressed (r : Inhibit.Summary ι) :=
  (liftPool r.finish,r.words,r.relayHits,r.detectorHits)

theorem ballots : Valid (w.map ballot) := by
  intro a e
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp e
  cases f : b.data <;> simp [Legal,ballot,f,full]

theorem vote_for : (send (ballot u) (liftPool s) i == .left) =
    (Inhibit.listens u s i && Inhibit.speaks u i) := by
  unfold send liftPool ballot Inhibit.listens compact
  dsimp only
  cases u.data <;> cases Inhibit.muted (s i) <;> cases Inhibit.speaks u i <;> rfl

theorem paid : (send (ballot u) (liftPool s) i != .silent) = Inhibit.listens u s i := by
  unfold send liftPool ballot Inhibit.listens compact
  dsimp only
  cases u.data <;> cases Inhibit.muted (s i) <;> cases Inhibit.speaks u i <;> rfl

theorem vote_eq : (answers g (ballot u) (liftPool s)).left = Inhibit.yes g u s := by
  simp only [answers,vote_for,Inhibit.yes]

theorem answered : (Inhibit.present g u s && Inhibit.yes g u s) = Inhibit.yes g u s := by
  apply Bool.eq_iff_iff.mpr
  simp [Inhibit.yes,Inhibit.present]
  grind

theorem ignore_tail (m : Inhibit.Mode) (a b p d : Bool) :
    advance (compact m) ⟨a,b⟩ (if p then full else empty) ⟨d,false⟩ =
    advance (compact m) ⟨a,false⟩ ⟨p,false⟩ ⟨d,false⟩ := by
  cases m <;> cases a <;> cases b <;> cases p <;> cases d <;> rfl

theorem project (h : Inhibit.present g u s = u.data) :
    step g (ballot u) (liftPool s) = liftPool (Inhibit.next g u s) := by
  funext i
  rw [step]
  change advance (compact (s i)) _ (if u.data then full else empty) ⟨u.drop i,false⟩ =
    compact (Inhibit.update (s i) (Inhibit.present g u s) (Inhibit.yes g u s) (u.drop i))
  rw [compact_step,answered,h]
  apply Eq.trans (ignore_tail _ _ _ _ _)
  simp only [vote_for,Inhibit.yes]

theorem renewal : (!free (liftPool s i)) = Inhibit.muted (s i) := by
  unfold liftPool compact
  cases Inhibit.muted (s i) <;> rfl

theorem match_overlap (h : Covered g s w) :
    common (run g (liftPool s) (w.map ballot)) = compressed (Inhibit.play g s w) := by
  induction w generalizing s
  · rfl
  rename_i u w ih
  obtain ⟨ok,tail⟩ := h
  have y := ih tail
  simp only [common,compressed,Prod.mk.injEq] at y
  rw [List.map_cons,run,project ok,Inhibit.play]
  simp only [common,compressed,List.map_cons,vote_eq,paid,renewal,y.1,y.2.1,y.2.2.1,y.2.2.2]
  rfl

theorem anchored (z : i ∈ g) (b : Inhibit.muted (s i) = false)
    (e : ∀ u ∈ w, u.drop i = false) : Covered g s w := by
  induction w generalizing s
  · trivial
  rename_i u w ih
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp [Inhibit.present,Inhibit.listens]
    grind
  apply ih _ (fun a m => e a (List.mem_cons_of_mem _ m))
  rw [Inhibit.next,Inhibit.tail_pins,b,e _ List.mem_cons_self]
  simp

def alone : Inhibit.Command Unit := ⟨true,true,fun _ => true,fun _ => true⟩

theorem revival :
    (Inhibit.play [()] Inhibit.initial [alone,alone,alone]).words = [true,false,true] ∧
    (run [()] (liftPool Inhibit.initial) ([alone,alone,alone].map ballot)).words.map Pair.left =
      [true,false,false] := by
  decide +kernel

end Pinwheel.Collective.Flow
