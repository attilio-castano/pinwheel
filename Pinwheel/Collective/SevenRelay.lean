import Pinwheel.Collective.SevenTwo
import Pinwheel.Collective.SevenClosed

/-! Feed each pre-edge output into the two pulled-up wires.
On every clock the fault can replace its own drive. Every receiver
sees the same pair. The eighth chip has no connected output. -/
namespace Pinwheel.Collective.Seven.Forward

open Program.StreamingReady

def pins (f : Plan) (q : Trial) (i : Participant) := Part.voter (f i) (q.vote i)

def override (j : Participant) (w : Bool) (honest : Participant → Bool) (i : Participant) :=
  if i = j then w else honest i

def lineAt (j : Participant) (w : Bool) (honest : Participant → Bool) :=
  Election.lineBits (override j w honest)

def first (q : Trial) := test.matches (lineAt q.fault q.first q.vote)

def echo (f : Plan) (q : Trial) (i : Participant) :=
  (pins f q i).pull (first q) false 20

def second (f : Plan) (q : Trial) := test.matches (lineAt q.fault q.second (echo f q))

/-- All four combinations at the two contacts are allowed. -/
def action (q : Trial) (other : Nat → Bool) (t : Nat) :=
  if t = 9 then q.first else if t = 20 then q.second else other t

def drive (f : Plan) (q : Trial) (h : List (BitVec 2)) (i : Participant) :=
  ((pins f q i).run h).pins.enabled[0]

def run (f : Plan) (q : Trial) (other : Nat → Bool) : Nat → List (BitVec 2)
  | 0 => []
  | t+1 => let h := run f q other t
           lineAt q.fault (action q other t) (drive f q h) :: h

variable {f : Plan} {q : Trial} {other : Nat → Bool} {t : Nat} {i : Participant}

theorem arbitrary (j vote) (w : Nat → Bool) : action ⟨j,vote,w 9,w 20⟩ w = w := by
  funext t
  by_cases h : t = 9
  · simp [action,h]
  by_cases k : t = 20 <;> simp [action,h,k]

theorem size (f q other t) : (run f q other t).length = t := by
  induction t <;> simp_all [run]

theorem first_drive (r) : ∀ x a b, (Part.voter r x).pull a b 9 = x := by
  cases r <;> decide +kernel

theorem second_drive (r) : ∀ x a b, (Part.voter r x).pull a b 20 =
    (Part.voter r x).pull a false 20 := by
  cases r <;> decide +kernel

theorem previous (r) : ∀ x a, (Part.voter r x).pull a false 20 = true ↔
    if a then r ≠ .release ∨ x = false else r = .idle := by
  cases r <;> decide +kernel

theorem sources (ih : Part.Seen (first q) (second f q) (run f q other t)) :
    (t = 9 → drive f q (run f q other t) = q.vote) ∧
    (t = 20 → drive f q (run f q other t) = echo f q) := by
  have on (enough : 2 ≤ t) (i) : drive f q (run f q other t) i =
      (pins f q i).pull (first q) (second f q) t := by
    have eq := (ih.prediction (pins f q i) (by rw [size]; exact enough)).1
    rw [size] at eq
    rw [drive,eq]
    exact (show ∀ x, (Echo.wire x).enabled.getLsbD 0 = x by decide +kernel) _
  constructor
  · intro h
    subst t
    funext i
    rw [on (by decide)]
    exact first_drive ..
  intro h
  subst t
  funext i
  rw [on (by decide)]
  exact second_drive ..

theorem inputs (f q other t) :
    Part.Seen (first q) (second f q) (run f q other t) := by
  induction t
  · exact True.intro
  rename_i t ih
  rw [run]
  refine ⟨ih,?_⟩
  unfold Part.Matches
  rw [size]
  constructor
  · intro eq
    rw [(sources ih).1 eq,eq]
    rfl
  intro eq
  rw [(sources ih).2 eq,eq]
  rfl

theorem wires (j w honest test') (ok : ∀ i, honest i = true ↔ test' i) :
    test.matches (lineAt j w honest) = true ↔ Whole (tap j w test') := by
  rw [lineAt,(Election.bits _).read]
  unfold Whole Both
  apply forall_congr'
  intro s
  constructor
  · rintro ⟨i,side,low⟩
    by_cases eq : i = j
    · subst i
      exact .inl ⟨side,by simpa [override] using low⟩
    exact .inr ⟨i,side,eq,(ok i).mp (by simpa [override,eq] using low)⟩
  rintro (⟨side,low⟩|⟨i,side,good,low⟩)
  · exact ⟨j,side,by simp [override,low]⟩
  exact ⟨i,side,by simp [override,good,(ok i).mpr low]⟩

theorem entry (q) : first q = true ↔ yes q := by
  exact wires _ _ _ _ (fun _ => .rfl)

theorem returnVote (f q) : second f q = true ↔ Whole (pair f q) := by
  apply wires
  intro i
  by_cases h : yes q <;> simp [echo,pins,previous,entry,reply,h]

end Pinwheel.Collective.Seven.Forward
