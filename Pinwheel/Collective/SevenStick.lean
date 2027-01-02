import Pinwheel.Collective.SevenFlash

/-! The canonical execution stays put after decision.
The unbounded negative case keeps polling but cannot be prompted
by one driver with all honest outputs now released. -/
namespace Pinwheel.Collective.Seven.Aperture

open Program.StreamingReady
open Machine (Setup Port actual ahead tick fill)
open Record (Log Net Votes Voter)

variable {m x d : Bool} {k n : Nat} {s : State 1} {r : Record.State Bool}
  {h : Log Bool} {i j : Voter} {b : Votes}

theorem hold (late : 8 ≤ k) (ex : Expect m x d k s) :
    Expect m x d (k+1) (tick (image m) s (canonical (marker d k))) := by
  obtain ⟨op,pins,tail⟩ := ex
  obtain ⟨ph,cur⟩ := tail late
  rw [if_neg (by omega)] at pins
  have miss : canonical (marker d k) = 3 := by simp [marker,canonical,show k ≠ 4 by omega]
  rw [miss]
  cases d <;> cases m <;> simp only [Bool.false_eq_true,↓reduceIte] at ph
  all_goals simp only [Expect,Machine.tick,clock,engine,Machine.fill,ph,cur,pins]
  all_goals simp [ask,State.waitReady,Guard.matches,Instruction.guard,WaitLimit.expires,
    show k+1 ≠ 2 by omega]

theorem fixed (m x d k) : Expect m x d k (ref m x d k) := by
  induction k
  · exact first_nine m x d 0
  rename_i k ih
  by_cases late : 8 ≤ k
  · exact hold late ih
  exact first_nine m x d ⟨k+1,by omega⟩

theorem normal (r : Record.State Bool) (m x) :
    ((elector m x).raw r == 0) = contact r := by
  exact (show ∀ u v : Bool, ((BitVec.ofBool (!v) ++ BitVec.ofBool (!u)) == 0#2) =
    (u && v) by decide +kernel) (r false) (r true)

theorem mask (v : BitVec 2) (m) : (ask m).guard.matches v = (v == 0) := by
  exact (show ∀ (w : BitVec 2) b, (ask b).guard.matches w = (w == 0) by decide +kernel) v m

theorem normalize (ex : Expect m x d k s) (eq : contact r = marker d k) :
    tick (image m) s ((elector m x).raw r) = tick (image m) s (canonical (marker d k)) := by
  apply Machine.Seen.tick_eq
  · intro _
    change s.current.guard.matches ((elector m x).raw r) =
      s.current.guard.matches (canonical (marker d k))
    rcases ex.1 with a|a|a
    · simp [a,Instruction.guard,Guard.matches]
    · simp [a,vote,Instruction.guard,Guard.matches]
    rw [a,mask,mask,normal,eq]
    cases marker d k <;> rfl
  intro _ save
  have impossible : (s.current.isStream && s.current.cell.receive) = false := by
    rcases ex.1 with a|a|a <;> rw [a] <;> rfl
  have out := (captures_fields _ save)
  have bad : (s.current.isStream && s.current.cell.receive) = true :=
    Bool.and_eq_true_iff.mpr ⟨out.1,out.2.1⟩
  exact (Bool.false_ne_true (impossible.symm.trans bad)).elim

def Pattern (d : Bool) : Log Bool → Prop
  | [] => True
  | s :: h => Pattern d h ∧ contact s = marker d h.length

theorem Pattern.before (pat : Pattern d h) (early : h.length ≤ 4) (b : Bool) :
    Pattern b h := by
  induction h
  · trivial
  rename_i r h ih
  rw [List.length_cons] at early
  have off : (h.length == 4) = false := by simp; omega
  exact ⟨ih pat.1 (by omega),pat.2.trans (by simp [marker,off])⟩

theorem Pattern.state (pat : Pattern d h) (m x) :
    (elector m x).look h = ref m x d h.length := by
  induction h
  · rfl
  rename_i s h ih
  change tick (image m) ((elector m x).look h) ((elector m x).raw s) =
    ref m x d (h.length+1)
  rw [ih pat.1,normalize (fixed ..) pat.2,ref]

theorem Pattern.exec (pat : Pattern d h) (m x) (size : 2 ≤ h.length) :
    ∃ u v, (elector m x).run h = fill (ref m x d (h.length-2)) u v := by
  obtain _|⟨s,h⟩ := h
  · contradiction
  obtain _|⟨r,h⟩ := h
  · contradiction
  refine ⟨(elector m x).raw s,(elector m x).raw r,?_⟩
  simp only [Port.run,List.map_cons,Machine.shift,List.length_cons]
  exact congrArg (fun u => fill u ((elector m x).raw s) ((elector m x).raw r))
    (pat.1.1.state m x)

theorem Pattern.pins (pat : Pattern d h) (m x) :
    ((elector m x).run h).pins = if h.length = 4 ∧ x then {enabled := 1} else {} := by
  by_cases long : 2 ≤ h.length
  · obtain ⟨u,v,e⟩ := pat.exec m x long
    rw [e]
    have eq : h.length - 2 = 2 ↔ h.length = 4 := by omega
    simpa only [fill,eq] using (fixed m x d (h.length-2)).2.1
  match h with
  | [] => rfl
  | [_] => rfl
  | _::_::_ => simp at long

theorem Pattern.outcome (pat : Pattern d h) (m x) (late : 10 ≤ h.length) :
    ((elector m x).run h).phase =
      (if d then .completed else if m then .fault else .waiting) := by
  obtain ⟨u,v,e⟩ := pat.exec m x (by omega)
  rw [e]
  exact ((fixed m x d (h.length-2)).2.2 (by omega)).1

end Pinwheel.Collective.Seven.Aperture
