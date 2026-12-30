import Pinwheel.Collective.Windows

/-! L guards, each testing the same data and its predecessor's
output. All L busy times use exactly the same reference clock. -/
namespace Pinwheel.Collective.Filter

abbrev Chain (a : Nat) := Nat → Node a

def endData (t k : Nat) := t+4*k+3
def startDrain (t k d : Nat) := endData t k+4*d
def origin (t k : Nat) := endData t k+4*(k+1)
def stop (t k : Nat) (x : Word) (d : Nat) := origin t k - 4*tally x k d

def Shape (D : Word) (t k : Nat) (x : Word) :=
  line D t k x ∧ (∀ i, t+4*k ≤ i → i < endData t k → D i = false) ∧
  ∀ i, endData t k ≤ i → i ≤ origin t k → D i

structure Launch {a : Nat} (c : Chain a) (D : Word) (t k l : Nat) (x : Word) : Prop where
  depth : l ≤ k
  wave : Shape D t k x
  head : ∀ i, t ≤ i → i ≤ origin t k → sense (c 0) i = D i
  wires : ∀ d, d+1 < l → ∀ i, t ≤ i → i ≤ origin t k →
    sense (c (d+1)) i = (D i && out (c d) i)
  armed : ∀ d, d < l → Armed (c d) t (k-d+1)
  initial : ∀ d, d < l → out (c d) t = false ∧ out (c d) (t+1) = false
  quiet : ∀ d, d < l → Quiet (c d) t (origin t k)

variable {a d k l t j : Nat} {D x : Word} {c : Chain a}

def Report (h : Node a) (t k : Nat) (x : Word) (d : Nat) :=
  slots (out h) (t+4) k (window x d) ∧
  Train (out h) (t+4*k+2) (startDrain t k d+4) (origin t k) ∧ Fell h (stop t k x d)

theorem Launch.report (s : Launch c D t k l x) (ok : d < l)
    (active : Active (sense (c d)) t k (startDrain t k d) (origin t k) (window x d)) :
    Report (c d) t k x d := by
  let n := k-d-tally x k d
  have bound := tally_bound x k d
  have le := s.depth
  have cap : k-d+1 = total (window x d) k + (n+1) := by change _ = tally x k d + _; omega
  have ends : stop t k x d = startDrain t k d + 4*(n+1) := by
    unfold stop startDrain origin; omega
  have start := s.armed d ok
  rw [cap] at start
  unfold Report
  rw [ends]
  apply stage start active
  · unfold startDrain endData; omega
  · unfold startDrain origin; omega
  intro i lo hi
  apply s.quiet d ok _ _ hi
  unfold startDrain endData at lo
  omega

theorem Launch.zero (s : Launch c D t k l x) (ok : 0 < l) :
    Report (c 0) t k x 0 := by
  apply s.report ok
  have head (i : Nat) (lo : t ≤ i) (hi : i ≤ endData t k) :=
    s.head i lo (Nat.le_trans hi (Nat.le_add_right _ _))
  rw [window, show startDrain t k 0 = endData t k by rfl]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro j hj
    unfold heldFor
    rw [head _ (by omega) (by unfold endData; omega), head _ (by omega) (by unfold endData; omega)]
    exact s.wave.1.1 j hj
  · intro j hj
    rw [head _ (by omega) (by unfold endData; omega), head _ (by omega) (by unfold endData; omega)]
    exact s.wave.1.2 j hj
  · intro i lo hi
    rw [head _ (by omega) (by omega)]
    exact s.wave.2.1 _ lo hi
  intro i hi
  rw [s.head _ (by unfold endData; omega) hi]
  exact s.wave.2.2 _ (by omega) hi

theorem Launch.before (s : Launch c D t k l x) (ok : d < l)
    (p : Report (c d) t k x d) : slots (out (c d)) t k (prev (window x d)) := by
  intro j hj
  cases j
  · exact s.initial d ok
  rename_i j
  unfold heldFor
  rw [prev, show t+4*(j+1) = t+4+4*j by omega]
  exact p.1 _ (by omega)

theorem Launch.next (s : Launch c D t k l x) (ok : d+1 < l)
    (p : Report (c d) t k x d) : Report (c (d+1)) t k x (d+1) := by
  apply s.report ok
  have before := s.before (by omega : d < l) p
  have lead (i : Nat) (lo : t ≤ i) (hi : i ≤ endData t k) :=
    s.wires d ok i lo (Nat.le_trans hi (Nat.le_add_right _ _))
  rw [show startDrain t k (d+1) = startDrain t k d+4 by unfold startDrain; omega]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro j hj
    unfold heldFor
    rw [lead _ (by omega) (by unfold endData; omega), lead _ (by omega) (by unfold endData; omega)]
    rw [(s.wave.1.1 j hj).1, (s.wave.1.1 j hj).2, (before j hj).1, (before j hj).2, window]
    exact ⟨rfl,rfl⟩
  · intro j hj
    rw [lead _ (by omega) (by unfold endData; omega), lead _ (by omega) (by unfold endData; omega)]
    simp [(s.wave.1.2 j hj).1, (s.wave.1.2 j hj).2]
  · intro i lo hi
    have cap := s.depth
    rw [s.wires d ok _ (by omega) (by unfold origin; unfold startDrain at hi; omega)]
    by_cases early : i < endData t k
    · simp [s.wave.2.1 i lo early]
    simp [p.2.1.1 i (by unfold endData at early; omega) hi]
  intro i hi
  have after : endData t k ≤ startDrain t k d+4+4*i := by unfold startDrain; omega
  rw [s.wires d ok _ (by unfold endData at after; omega) hi, s.wave.2.2 _ after hi]
  exact (Bool.true_and _).trans (p.2.1.2 _ hi)

theorem Launch.all (s : Launch c D t k l x) (ok : d < l) :
    Report (c d) t k x d := by
  induction d
  · exact s.zero ok
  rename_i d ih
  exact s.next ok (ih (by omega))

theorem Launch.measure (s : Launch c D t k l x) (ok : d < l) :
    ∃ f, Fell (c d) f ∧ f + 4*tally x k d = origin t k := by
  refine ⟨_, (s.all ok).2.2, ?_⟩
  have cap := tally_bound x k d
  unfold stop origin
  omega

end Pinwheel.Collective.Filter
