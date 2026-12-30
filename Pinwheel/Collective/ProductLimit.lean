import Pinwheel.Collective.ProductSelection

/-! Give one listener the entire intersection of two fixed streams.
It may ask for triangle parity with any third graph afterwards.
The observation is sufficient exactly when the listener can recover
the whole matrix product. The finite exclusion runs in PinwheelWitness. -/
namespace Pinwheel.Collective.Triangle

variable {k : Nat} {p q : Encoder k} {d : M → BitVec k → Bool}

def Answers (p q : Encoder k) (d : M → BitVec k → Bool) :=
  ∀ a b c, d a (p b &&& q c) = tri a b c

def Multiplies (p q : Encoder k) (decode : BitVec k → M) :=
  ∀ b c, decode (p b &&& q c) = mul b c

def readProduct (d : M → BitVec k → Bool) (s : BitVec k) := dual fun x => d x s

def query (a : M) (s : BitVec 7) := odd (pop (cycle 0 a &&& s))

theorem Answers.recoverProduct (ok : Answers p q d) : Multiplies p q (readProduct d) := by
  intro b c
  have all : (fun a => d a (p b &&& q c)) = pair (mul b c) := by
    funext a
    rw [ok, rotate]
    rfl
  rw [readProduct, all, recover]

theorem sufficient : (∃ d, Answers p q d) ↔ ∃ decode, Multiplies p q decode := by
  constructor
  · rintro ⟨d, ok⟩
    exact ⟨_, ok.recoverProduct⟩
  · rintro ⟨decode, ok⟩
    refine ⟨fun a s => pair (decode s) a, ?_⟩
    intro a b c
    change pair (decode _) a = _
    rw [ok, rotate]
    rfl

theorem reuse : Answers (cycle 1) (cycle 2) query := by
  intro a b c
  rw [query, ← BitVec.and_assoc]
  exact (check a b c).2.2.1

theorem multiply : Multiplies (cycle 1) (cycle 2) (readProduct query) := by
  exact reuse.recoverProduct

theorem shorten (le : k ≤ 6) {decode : BitVec k → M} (ok : Multiplies p q decode) :
    Search.Separates mul (fun a => (p a).setWidth 6) (fun a => (q a).setWidth 6) := by
  intro a b c e same
  rw [← ok, ← ok c e]
  apply congrArg decode
  rw [← BitVec.setWidth_and, ← BitVec.setWidth_and] at same
  have eq := congrArg (BitVec.setWidth k) same
  simpa only [BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_eq] using eq

theorem productBound (checked : Search.row 6 [] Search.cols = false)
    {decode : BitVec k → M} (ok : Multiplies p q decode) : 7 ≤ k := by
  apply Nat.le_of_not_lt
  intro short
  have eq := Search.accepted (shorten (Nat.le_of_lt_succ short) ok)
  exact Bool.false_ne_true (checked.symm.trans eq)

theorem answerBound (checked : Search.row 6 [] Search.cols = false)
    (ok : Answers p q d) : 7 ≤ k := by
  exact productBound checked ok.recoverProduct

theorem privateBound (checked : Search.row 6 [] Search.cols = false)
    {e : Encoder k} (ok : ∀ a b c, d a (e a &&& p b &&& q c) = tri a b c) : 7 ≤ k := by
  apply answerBound (p := p) (q := q) (d := fun a s => d a (e a &&& s)) checked
  intro a b c
  simpa only [BitVec.and_assoc] using ok a b c

theorem pad (le : 7 ≤ k) : ∃ (p q : Encoder k), ∃ d, Answers p q d := by
  refine ⟨fun b => (cycle 1 b).setWidth k, fun c => (cycle 2 c).setWidth k,
    fun a s => query a (s.setWidth 7), ?_⟩
  intro a b c
  change query a (((cycle 1 b).setWidth k &&& (cycle 2 c).setWidth k).setWidth 7) = _
  rw [← BitVec.setWidth_and, BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_eq]
  exact reuse a b c

end Pinwheel.Collective.Triangle
