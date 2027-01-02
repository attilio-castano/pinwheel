import Pinwheel.Collective.SevenSplit

/-! What is the extra cost of letting someone else hear
the answer? Two raw contacts, seven voters, one possible fault.
Each voter has a fixed role across all votes. This is the
two-contact abstraction, independent of arrival times. -/
namespace Pinwheel.Collective.Seven.Forward

inductive Role where
  | release | pulse | idle
  deriving DecidableEq

abbrev Plan := Participant → Role

structure Trial where
  fault : Participant
  vote : Participant → Bool
  first : Bool
  second : Bool

def Whole (w : Side → Prop) := ∀ s, w s

def tap (j : Participant) (sink : Bool) (honest : Participant → Prop) (s : Side) :=
  (bank j = s ∧ sink = true) ∨ ∃ i, bank i = s ∧ i ≠ j ∧ honest i

def yes (q : Trial) := Whole (tap q.fault q.first (fun i => q.vote i = true))

def reply (f : Plan) (q : Trial) (i : Participant) : Prop := by
  classical
  exact if yes q then f i ≠ .release ∨ q.vote i = false else f i = .idle

def pair (f : Plan) (q : Trial) := tap q.fault q.second (reply f q)

def record (f : Plan) (q : Trial) (i : Participant) :=
  yes q ∧ (q.vote i = true ∨ Whole (pair f q))

def Agreement (f : Plan) :=
  ∀ q i j, i ≠ q.fault → j ≠ q.fault → (record f q i ↔ record f q j)

def Recovery (f : Plan) :=
  ∃ read : (Side → Prop) → Prop, ∀ q, read (pair f q) ↔ yes q

def Cover (f : Plan) :=
  ∀ j s, ∃ i, bank i = s ∧ i ≠ j ∧ f i ≠ .release

variable {f : Plan} {q : Trial} {i j : Participant} {b : Side}

theorem Cover.second (cover : Cover f) (d : yes q) : Whole (pair f q) := by
  intro b
  obtain ⟨i,side,good,holds⟩ := cover q.fault b
  refine .inr ⟨i,side,good,?_⟩
  simp [reply,d,holds]

theorem Cover.answer (cover : Cover f) (q i) : record f q i ↔ yes q := by
  exact ⟨fun x => x.1,fun h => ⟨h,Or.inr (cover.second h)⟩⟩

theorem other_two :
    ∀ j k : Participant, ∀ b, ∃ i, bank i = b ∧ i ≠ j ∧ i ≠ k := by
  decide +kernel

def challenge (j k : Participant) : Trial := by
  exact ⟨j, fun i => decide (i ≠ k), false, false⟩

theorem majority (j k : Participant) : yes (challenge j k) := by
  intro b
  obtain ⟨i,side,good,other⟩ := other_two j k b
  exact .inr ⟨i,side,good,decide_eq_true other⟩

theorem local_iff (f : Plan) : Agreement f ↔ Cover f := by
  constructor
  · intro ok j b
    obtain ⟨k,far,good,_⟩ := other_two j j (!b)
    obtain ⟨i,_,honest,pos⟩ := other_two j k b
    have d := majority j k
    have first : record f (challenge j k) i := ⟨d,Or.inl (decide_eq_true pos)⟩
    have later := (ok _ i k honest good).mp first
    have hit := later.2.resolve_left (by simp [challenge])
    obtain bad|⟨r,side,live,sends⟩ := hit b
    · exact (Bool.false_ne_true bad.2).elim
    have ne : r ≠ k := by
      intro eq
      rw [eq,far] at side
      cases b <;> contradiction
    refine ⟨r,side,live,?_⟩
    rw [reply,if_pos d] at sends
    exact sends.resolve_right (by simp [challenge,ne])
  intro ok q i j _ _
  exact (ok.answer q i).trans (ok.answer q j).symm

theorem silent (j : Participant) :
    ¬yes ⟨j,fun _ => false,false,true⟩ := by
  intro d
  obtain h|⟨_,_,_,h⟩ := d false
  · exact Bool.false_ne_true h.2
  exact Bool.false_ne_true h

theorem ambiguity (cover : Cover f) (idle : f i = .idle) : ¬Recovery f := by
  rintro ⟨read,ok⟩
  obtain ⟨j,side,good,_⟩ := other_two i i (!(bank i))
  let q : Trial := ⟨j,fun _ => false,false,true⟩
  have no : ¬yes q := silent j
  have low : Whole (pair f q) := by
    intro s
    by_cases b : bank j = s
    · exact Or.inl ⟨b,rfl⟩
    have v : bank i = s := by cases s <;> cases h : bank i <;> simp_all
    exact .inr ⟨i,v,Ne.symm good,by rw [reply,if_neg no,idle]⟩
  have same : pair f q = pair f (challenge j i) := by
    funext s
    exact propext (iff_of_true (low s) (cover.second (majority j i) s))
  apply no
  apply (ok q).mp
  rw [same]
  exact (ok _).mpr (majority j i)

theorem Cover.listen (cover : Cover f) (off : ∀ i, f i ≠ .idle) (q : Trial) :
    Whole (pair f q) ↔ yes q := by
  refine ⟨?_,cover.second⟩
  intro both
  apply Classical.byContradiction
  intro no
  obtain bad|⟨i,_,_,sends⟩ := both (!(bank q.fault))
  · have impossible := bad.1
    cases e : bank q.fault <;> simp [e] at impossible
  rw [reply,if_neg no] at sends
  exact off i sends

theorem publish (f : Plan) :
    Agreement f ∧ Recovery f ↔ Cover f ∧ ∀ i, f i ≠ .idle := by
  rw [local_iff]
  constructor
  · rintro ⟨cover,get⟩
    exact ⟨cover,fun _ idle => ambiguity cover idle get⟩
  rintro ⟨cover,off⟩
  exact ⟨cover,Whole,cover.listen off⟩

end Pinwheel.Collective.Seven.Forward
