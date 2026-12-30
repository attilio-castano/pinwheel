import Pinwheel.Collective.FeedbackIndex

/-! The low tail after the last input. A logical match uses a
credit at the raw test. When the last high ends, the guard goes
through fetch, then holds its idle level. X remains low. -/
namespace Pinwheel.Collective.Feedback.Drain

open Cycle

structure State where
  joint : Joint
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

/-- A guard with no more credits finishes the pending high.
Fetch is a release. C then stays released, E goes low. -/
def openAt (p : Profile) (idle : Bool) (q : Nat) : Nat → Bool
  | 0 => (q == p.lo.val+2) || (idle && decide (q < p.lo.val+2))
  | _+1 => p.releases q

def fire (n : Nat) (x : Bool) : Bool := match n with
  | 0 => false
  | _+1 => x

def debit (q n : Nat) (x : Bool) := if q == 0 && x then n-1 else n

def next : State → State
  | ⟨s,l,r⟩ =>
    ⟨⟨tick 6 s.qc (fire l (!s.v)), tick 11 s.qe (fire r s.u),
      s.nextU, s.nextV, openAt c true s.qc l, openAt e false s.qe r⟩,
      debit s.qc l (!s.v), debit s.qe r s.u⟩

def after (s : State) : Nat → State
  | 0 => s
  | n+1 => next (after s n)

/-- The raw index in this model is two clocks before fetch. -/
def Left (s : State) (i : Nat) :=
  (after s i).left = 0 ∧ (after s i).joint.qc = 4
deriving Decidable

def Right (s : State) (i : Nat) :=
  (after s i).right = 0 ∧ (after s i).joint.qe = 2
deriving Decidable

def both (s : State) (a b : Nat) :=
  2 ≤ a ∧ 2 ≤ b ∧ Left s (a-2) ∧ Right s (b-2)
deriving Decidable

def start (a b : Nat) : State := ⟨phase 0, a+1, b+1⟩

variable (s : State) (a b : Nat)

theorem add : after s (a+b) = after (after s a) b := by
  induction b
  · rfl
  rename_i b ih
  rw [Nat.add_succ, after, ih, after]

/-- Add spare credits on either guard. -/
def extra (s : State) (l r : Nat) := {s with left := l+s.left, right := r+s.right}

def spare (s : State) (l r : Nat) := (l = 0 ∨ 0 < s.left) ∧ (r = 0 ∨ 0 < s.right)
deriving Decidable

theorem debit_le (q n : Nat) (x : Bool) : debit q n x ≤ n := by
  unfold debit
  split <;> omega

theorem earlier (h : spare (next s) a b) : spare s a b := by
  obtain ⟨j,l,r⟩ := s
  have := debit_le j.qc l (!j.v)
  have := debit_le j.qe r j.u
  simp only [spare,next] at h ⊢
  omega

theorem liftStep (h : spare s a b) : next (extra s a b) = extra (next s) a b := by
  obtain ⟨j,l,r⟩ := s
  simp only [spare] at h
  cases l <;> cases r <;> simp [next, fire, extra, debit, openAt] at h ⊢
  all_goals grind

theorem extend (i : Nat) (h : spare (after s i) a b) :
    after (extra s a b) i = extra (after s i) a b := by
  induction i
  · rfl
  rename_i i ih
  have prev := earlier _ _ _ h
  rw [after, ih prev, liftStep _ _ _ prev, after]

theorem lift {s u : State} {i : Nat} (hop : after s i = u) (h : spare u a b) :
    after (extra s a b) i = extra u a b := by
  rw [extend _ _ _ _ (by rwa [hop]), hop]

theorem period : after (start (a+2) (b+1)) 12 = start a b := by
  have moved := lift a b (show after (start 2 1) 12 = start 0 0 by decide +kernel)
    ⟨Or.inr (by decide), Or.inr (by decide)⟩
  simpa only [extra,start] using moved

theorem Left.skip {s u : State} {t n : Nat} (hop : after s t = u) (ok : Left u n) :
    Left s (t+n) := by
  simpa only [Left, add, hop] using ok

theorem Right.skip {s u : State} {t n : Nat} (hop : after s t = u) (ok : Right u n) :
    Right s (t+n) := by
  simpa only [Right, add, hop] using ok

/-- After the other guard has gone idle, either stream has its
ordinary period. Use the last raw hit as the marked point. -/
def cOnly (a : Nat) : State := ⟨⟨0,0,true,false,true,false⟩,a+1,0⟩
def eOnly (b : Nat) : State := ⟨⟨0,0,true,true,true,true⟩,0,b+1⟩

theorem everySix : after (cOnly (a+1)) 6 = cOnly a := by
  have s := lift a 0 (show after (cOnly 1) 6 = cOnly 0 by decide +kernel)
    ⟨Or.inr (by decide),Or.inl rfl⟩
  simpa only [extra,cOnly] using s

theorem everyEleven : after (eOnly (b+1)) 11 = eOnly b := by
  have s := lift 0 b (show after (eOnly 1) 11 = eOnly 0 by decide +kernel)
    ⟨Or.inl rfl,Or.inr (by decide)⟩
  simpa only [extra,eOnly] using s

theorem soloC : Left (cOnly a) (2+6*a) := by
  induction a
  · decide +kernel
  rename_i a ih
  rw [show 2+6*(a+1) = 6+(2+6*a) by omega]
  exact ih.skip (everySix a)

theorem soloE : Right (eOnly b) (9+11*b) := by
  induction b
  · decide +kernel
  rename_i b ih
  rw [show 9+11*(b+1) = 11+(9+11*b) by omega]
  exact ih.skip (everyEleven b)

theorem Left.more {s : State} {n : Nat} (ok : Left s n)
    (room : 0 < (after s n).right) : Left (extra s 0 b) n := by
  rw [Left, extend _ _ _ _ ⟨Or.inl rfl,Or.inr room⟩]
  simpa [Left,extra] using ok

theorem Right.more {s : State} {n : Nat} (ok : Right s n)
    (room : 0 < (after s n).left) : Right (extra s a 0) n := by
  rw [Right, extend _ _ _ _ ⟨Or.inr room,Or.inl rfl⟩]
  simpa [Right,extra] using ok

theorem Left.alone {s : State} {n : Nat} (hop : after s n = cOnly 0) :
    Left (extra s a 0) (n+(2+6*a)) := by
  apply (soloC a).skip
  exact lift a 0 hop ⟨Or.inr (by decide), Or.inl rfl⟩

theorem Right.alone {s : State} {n : Nat} (hop : after s n = eOnly 0) :
    Right (extra s 0 b) (n+(9+11*b)) := by
  apply (soloE b).skip
  exact lift 0 b hop ⟨Or.inl rfl, Or.inr (by decide)⟩

end Pinwheel.Collective.Feedback.Drain
