import Pinwheel.Collective.SevenRelay

/-! Agreement and correct forwarding for the installed images.
Quantify over every fault location, proposal vector, per-edge fault
and deadline from 36 onwards. No post-launch host input. -/
namespace Pinwheel.Collective.Seven.Forward

open Program.StreamingReady

def status (d : Bool) : Phase := if d then .completed else .fault

def final (f : Plan) (q : Trial) (other : Nat → Bool) (t : Nat) (p : Part) :=
  (p.run (run f q other t)).phase

def Ballots (f : Plan) :=
  ∀ q other t, 36 ≤ t → ∀ i, i ≠ q.fault →
    final f q other t (pins f q i) = status (first q)

def Handoff (f : Plan) :=
  ∀ q other t, 36 ≤ t →
    final f q other t .listener = status (first q)

variable {f : Plan} {q : Trial} {other : Nat → Bool} {t : Nat} {i : Participant}

theorem deadline (f q other) (late : 36 ≤ t) (p) :
    final f q other t p = status (Part.answer (first q) (second f q) p) := by
  have out := ((inputs f q other t).prediction p (by rw [size]; omega)).2
  have bound := Part.bound p (first q) (second f q)
  rw [if_neg (by rw [size]; omega)] at out
  exact out

theorem honest (q) : Valid (failed (some q.fault)) q.vote (first q) := by
  apply (seven (some q.fault)).valid (sink := override q.fault q.first q.vote)
  · intro i hi
    have neq : i ≠ q.fault := Ne.symm (by simpa [failed] using hi)
    simp [override,neq]
  exact (Election.bits _).read

theorem completed : ∀ d, status d = .completed ↔ d = true := by
  decide +kernel

theorem voter (f q other) (late : 36 ≤ t) (i) :
    final f q other t (pins f q i) = .completed ↔ record f q i := by
  rw [deadline _ _ _ late]
  simp [completed,pins,Part.answer,record,entry,returnVote]

theorem audience (f q other) (late : 36 ≤ t) :
    final f q other t .listener = .completed ↔ Whole (pair f q) := by
  rw [deadline _ _ _ late]
  simp [Part.answer,completed,returnVote]

theorem vote_iff (f : Plan) : Ballots f ↔ Cover f := by
  constructor
  · intro ok
    apply (local_iff f).mp
    intro q i j hi hj
    let other := fun _ : Nat => false
    have read (k) (good : k ≠ q.fault) := ok q other 36 (Nat.le_refl _) k good
    rw [← voter f q other (Nat.le_refl 36) i,← voter f q other (Nat.le_refl 36) j,
      read i hi,read j hj]
  intro ok q other t late i _
  rw [deadline _ _ _ late]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [Part.answer,pins,entry,returnVote]
  exact fun h => Or.inr (ok.second h)

theorem handoff_iff (f : Plan) :
    Ballots f ∧ Handoff f ↔ Cover f ∧ ∀ i, f i ≠ .idle := by
  rw [vote_iff]
  constructor
  · rintro ⟨cover,reply⟩
    apply (publish f).mp
    refine ⟨(local_iff f).mpr cover,Whole,?_⟩
    intro q
    let other := fun _ : Nat => false
    rw [← audience f q other (Nat.le_refl 36),reply q other 36 (Nat.le_refl 36),completed,entry]
  rintro ⟨cover,release⟩
  refine ⟨cover,?_⟩
  intro q other t late
  rw [deadline _ _ _ late]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [Part.answer,returnVote,entry]
  exact cover.listen release q

def Consistent (f : Plan) :=
  ∀ q other t, 36 ≤ t → ∀ i j, i ≠ q.fault → j ≠ q.fault →
    final f q other t (pins f q i) = final f q other t (pins f q j)

def installed (f : Plan) (q : Trial) (l : List Participant) :=
  (l.map fun i => (pins f q i).words.length).sum

theorem consensus (f) : Consistent f ↔ Ballots f := by
  constructor
  · intro ok
    apply (vote_iff f).mpr
    apply (local_iff f).mp
    intro q i j hi hj
    let other := fun _ : Nat => false
    rw [← voter f q other (Nat.le_refl 36) i,← voter f q other (Nat.le_refl 36) j,
      ok q other 36 (Nat.le_refl 36) i j hi hj]
  exact fun ok q w t late i j hi hj => (ok q w t late i hi).trans (ok q w t late j hj).symm

theorem tally (f q l) : installed f q l = 2*l.length +
    (l.filter fun i => decide (f i = .pulse)).length := by
  induction l
  · rfl
  rename_i i l ih
  have line : installed f q (i::l) = (pins f q i).words.length + installed f q l := rfl
  rw [line,ih,List.filter_cons,List.length_cons]
  unfold pins
  cases e : f i <;> simp [Part.words,Part.image,Program.length,Echo.code] <;> omega

theorem cost (f q) : installed f q (List.finRange 7) = words f ∧
    (Consistent f → Handoff f → 18 ≤ words f) := by
  constructor
  · rw [tally]
    rfl
  intro ok listener
  have right := (handoff_iff f).mp ⟨(consensus f).mp ok,listener⟩
  have both := (publish f).mpr right
  exact (price f).2 both.1 both.2

end Pinwheel.Collective.Seven.Forward
