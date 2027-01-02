import Pinwheel.Collective.SevenPoll

/-! A path to normal completion, with unsuccessful polls
and trailing idle clocks removed. Preserve every actual capture,
in order, and the retained state except the two sampler stages. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady

variable {a : Nat} {p : Program} {s r : State a}
  {x y z : BitVec 2} {g h : List (BitVec 2)}

inductive Path (p : Program) : State a → List Bool → State a → Prop
  | endAt {s : State a} : s.phase = .completed → Path p s [] s
  | next {s : State a} {x : BitVec 2} {l : List Bool} {r : State a} :
      s.phase ≠ .completed → s.phase ≠ .fault →
      (s.phase = .waiting → test s x = true) →
      Path p (trim (tick p s x)) l r → Path p s (event s x ++ l) r

variable {l m : List Bool} {q : State a} {count : BitVec 16}

theorem Path.alive (path : Path p s l r) : s.phase ≠ .fault := by
  cases path
  · intro bad
    rename_i ph
    rw [ph] at bad
    contradiction
  assumption

theorem Path.before (path : Path p (trim (tick p s x)) l r) :
    Path p (trim s) (event s x ++ l) r := by
  have safe := path.alive
  rw [trim_phase] at safe
  by_cases stop : s.phase = .completed
  · obtain ⟨end',no⟩ := kept stop p x
    rw [no,List.nil_append]
    rw [end'] at path
    exact path
  have live : s.phase ≠ .fault := by
    intro fail
    apply safe
    simp only [phase_eq,engine,show (fill s 0 x).phase = .fault from fail]
  by_cases pass : s.phase = .waiting → test s x = true
  · obtain ⟨agree,bit⟩ := hit pass p
    rw [← bit]
    exact .next stop live pass (agree.symm ▸ path)
  obtain ⟨waiting,no⟩ := Classical.not_imp.mp pass
  have miss : test s x = false := Bool.eq_false_iff.mpr no
  have room : s.current.guard.limit.expires s.countdown = false :=
    Bool.eq_false_iff.mpr fun late => safe (expired waiting miss late p)
  obtain ⟨stay,none⟩ := retry waiting miss room p
  rw [stay] at path
  simpa only [none,List.nil_append] using path

def collected (a : Nat) (p : Program) (count : BitVec 16) :
    List (BitVec 2) → List Bool
  | [] => []
  | x :: h => collected a p count h ++ event (ahead a p count h) x

theorem Path.prepend (path : Path p (trim (ahead a p count h)) l r) :
    Path p (trim (ahead a p count [])) (collected a p count h ++ l) r := by
  induction h generalizing l
  · exact path
  rename_i x h ih
  rw [collected,List.append_assoc]
  exact ih path.before

theorem finished (ok : (ahead a p count h).phase = .completed) :
    Path p (trim (ahead a p count [])) (collected a p count h) (trim (ahead a p count h)) := by
  have walk : Path p (trim (ahead a p count h)) [] (trim (ahead a p count h)) := .endAt ok
  simpa only [List.append_nil] using walk.prepend

end Pinwheel.Collective.Seven.Machine
