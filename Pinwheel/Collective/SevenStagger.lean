import Pinwheel.Collective.SevenStick

/-! Close the pulse protocol on the same network used for
the impossibility theorem. At every other tick even the most
persistent fault has only one bank. No assumption about its
actions before or after the sampled tick. -/
namespace Pinwheel.Collective.Seven.Aperture

open Program.StreamingReady
open Machine (Setup Port actual ahead tick fill)
open Record (Log Net Votes Voter)

variable {m x d : Bool} {k n : Nat} {s : State 1} {r : Record.State Bool}
  {h : Log Bool} {i j : Voter} {b : Votes}

theorem Pattern.enable (pat : Pattern d h) (m i x w) :
    (fabric m).net.send i x h w = true ↔ h.length = 4 ∧ x = true := by
  change ((elector m x).run h).pins.enabled[0] = true ↔ _
  by_cases on : h.length = 4 ∧ x = true <;> simp [pat.pins,on]

theorem Pattern.origin (pat : Pattern d h)
    (edge : (fabric m).net.Step b j h r) (both : contact r = true) :
    h.length = 4 ∧ ∃ i, i ≠ j ∧ b i = true := by
  have opposite : r (!(bank j)) = true := by
    simp [contact] at both
    cases bank j
    · exact both.2
    exact both.1
  obtain bad|⟨i,wire,on⟩ := (edge _).2 opposite
  · change bank j = !(bank j) at bad
    cases e : bank j <;> simp [e] at bad
  obtain ⟨now,vote⟩ := (pat.enable _ _ _ _).mp on
  refine ⟨now,i,?_,vote⟩
  intro e
  change bank i = !(bank j) at wire
  subst i
  cases c : bank j <;> simp [c] at wire

theorem Pattern.valid (pat : Pattern d h)
    (edge : (fabric m).net.Step b j h r) (size : h.length = 4)
    (all : ∀ i, i ≠ j → b i = x) : contact r = x := by
  cases x
  · apply Bool.eq_false_iff.mpr
    intro both
    obtain ⟨_,i,good,vote⟩ := pat.origin edge both
    exact Bool.false_ne_true ((all i good).symm.trans vote)
  have always (w) : r w = true := by
    obtain ⟨i,side,live⟩ := (seven (some j)).witness w
    have good : i ≠ j := Ne.symm (by simpa [failed] using live)
    exact (edge w).1 ⟨i,good,side,(pat.enable _ _ _ _).mpr ⟨size,all i good⟩⟩
  simp [contact,always]

theorem run (ok : (fabric m).net.Allows b j h) :
    ∃ d, Pattern d h ∧ (4 < h.length → ∀ x, (∀ i, i ≠ j → b i = x) → d = x) := by
  induction ok
  · exact ⟨false,True.intro,by simp⟩
  rename_i g r before edge ih
  obtain ⟨d,pat,valid⟩ := ih
  by_cases now : g.length = 4
  · exact ⟨contact r,⟨pat.before (by omega) _,by simp [marker,now]⟩,
      fun _ _ all => pat.valid edge now all⟩
  have off : contact r = false := Bool.eq_false_iff.mpr fun both => now (pat.origin edge both).1
  have other : (g.length == 4) = false := by simpa using now
  exact ⟨d,⟨pat,by simp [off,marker,other]⟩,fun late =>
    valid (by rw [List.length_cons] at late; omega)⟩

theorem Pattern.read (pat : Pattern d h) (m i x) (late : 10 ≤ h.length) :
    (fabric m).net.read i x h = d := by
  change (((elector m x).run h).phase == Phase.completed) = d
  rw [pat.outcome m x late]
  cases m <;> cases d <;> rfl

theorem works (m) (late : 10 ≤ n) : (fabric m).net.Works n := by
  constructor
  · intro b j h ok size i k _ _
    obtain ⟨d,pat,_⟩ := run ok
    exact (pat.read _ _ _ (by omega)).trans (pat.read _ _ _ (by omega)).symm
  intro b j h ok size x votes i _
  obtain ⟨d,pat,valid⟩ := run ok
  exact (pat.read _ _ _ (by omega)).trans (valid (by omega) x votes)

theorem Pattern.unique (a : Pattern d h) (b : Pattern x h) (long : 4 < h.length) :
    d = x := by
  induction h
  · contradiction
  rename_i r g ih
  by_cases now : g.length = 4
  · have eq := a.2.symm.trans b.2
    simpa [marker,now] using eq
  exact ih a.1 b.1 (by rw [List.length_cons] at long; omega)

theorem Pattern.prefix (p : Pattern d (g ++ h)) : Pattern d h := by
  induction g
  · exact p
  rename_i _ _ ih
  exact ih p.1

theorem record (ok : (fabric m).net.Allows b j h) (late : 10 ≤ h.length) :
    ∃ d, (∀ x, (∀ i, i ≠ j → b i = x) → d = x) ∧
    ∀ g, (fabric m).net.Allows b j (g ++ h) → ∀ i, i ≠ j →
      let s := ((fabric m).port i (b i)).run (g ++ h)
      s.pins = {} ∧ s.phase = (if d then .completed else if m then .fault else .waiting) := by
  obtain ⟨d,pat,valid⟩ := run ok
  refine ⟨d,valid (by omega),?_⟩
  intro g more i _
  obtain ⟨e,a,_⟩ := run more
  have eq := pat.unique a.prefix (by omega)
  subst e
  have size : 10 ≤ (g ++ h).length := by simp; omega
  exact ⟨(a.pins m (b i)).trans (if_neg (by omega)),a.outcome _ _ size⟩

end Pinwheel.Collective.Seven.Aperture
