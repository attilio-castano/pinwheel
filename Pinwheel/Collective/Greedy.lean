import Std

/-! What can one fixed number of greedy guard matches
remember through the instant of its next eligible test? -/
namespace Pinwheel.Collective.Greedy

structure First (line : Nat → Bool) (q hit : Nat) : Prop where
  eligible : q ≤ hit
  active : line hit
  earliest : ∀ t, q ≤ t → line t → hit ≤ t

variable {s : Nat → Bool} {p q r t u : Nat}

def Path (s : Nat → Bool) (p q : Nat) : List Nat → Nat → Prop
  | [], endAt => endAt = q
  | h :: hs, endAt => First s q h ∧ Path s p (h+p) hs endAt

/-- Equal hit budgets preserve order. Delaying eligibility cannot
advance the next frame, even when the active ticks are arbitrary. -/
theorem monotone {xs ys : List Nat} (h : q ≤ r) (n : xs.length = ys.length)
    (a : Path s p q xs t) (b : Path s p r ys u) : t ≤ u := by
  induction xs generalizing ys q r
  · cases ys <;> simp_all [Path]
  · rename_i x xs ih
    cases ys
    · simp at n
    rename_i y ys
    obtain ⟨first, rest⟩ := a
    obtain ⟨second, tail⟩ := b
    have step := first.earliest y (Nat.le_trans h second.eligible) second.active
    exact ih (Nat.add_le_add_right step p) (by simpa using n) rest tail

theorem no_toggle {xs ys : List Nat} {f : Nat} (h : q < r) (n : xs.length = ys.length)
    (a : Path s p q xs (f+r)) (b : Path s p r ys (f+q)) : False := by
  have := monotone (Nat.le_of_lt h) n a b
  omega

/-- Reset the late phase to early on one waveform, and
preserve both phases on another, using just one hit.
The early hit on the latter is necessarily visible from late. -/
theorem no_one {z : Nat → Bool} {a b c f : Nat} (h : q < r)
    (kill : First z r a) (k : a + p = f + q)
    (early : First s q b) (e : b + p = f + q)
    (late : First s r c) (l : c + p = f + r) : False := by
  have := kill.eligible
  have := late.earliest b (by omega) early.active
  omega

/-- The decoder may inspect the entire list of accepted event times. -/
def Plays (s : Nat → Bool) (p q n t : Nat) (out : List Nat → Bool) (b : Bool) : Prop :=
  ∃ xs, xs.length = n ∧ Path s p q xs t ∧ out xs = b

private theorem two {out : List Nat → Bool} {b : Bool} (h : Plays s p q 2 t out b) :
    ∃ x y, First s q x ∧ First s (x+p) y ∧ t = y+p ∧ out [x,y] = b := by
  obtain ⟨xs, len, path, eq⟩ := h
  cases xs <;> simp at len
  rename_i x xs
  cases xs <;> simp at len
  rename_i y ys
  subst ys
  exact ⟨x, y, path.1, path.2.1, path.2.2, eq⟩

def joint (a b : Nat → Bool) (i : Nat) : Bool := a i && b i

/-- Independent bit encoders, a high guard on their shared
wired-AND line, a fixed pair of carry phases and two hits per
frame. Even five of the eight rows of a full adder are impossible.
Only the two generate rows need to return distinguishable sums. -/
theorem no_two {a₀ a₁ b₀ b₁ : Nat → Bool} {out : List Nat → Bool} {f : Nat}
    (h : q < r)
    (kill : Plays (joint a₀ b₀) p r 2 (f+q) out true)
    (le : Plays (joint a₀ b₁) p q 2 (f+q) out true)
    (ri : Plays (joint a₁ b₀) p q 2 (f+q) out true)
    (gen : Plays (joint a₁ b₁) p q 2 (f+r) out false)
    (late : Plays (joint a₁ b₁) p r 2 (f+r) out true) : False := by
  obtain ⟨x, y, k₁, k₂, ke, _⟩ := two kill
  obtain ⟨_, v, _, lx, el, _⟩ := two le
  obtain ⟨_, w, _, rx, er, _⟩ := two ri
  obtain ⟨i, j, g₁, g₂, ge, small⟩ := two gen
  obtain ⟨u, z, t₁, _, te, big⟩ := two late
  obtain rfl : v = y := by omega
  obtain rfl : w = v := by omega
  obtain rfl : z = j := by omega
  have neq : i ≠ u := by rintro rfl; simp_all
  have first : i < r := by
    have := g₁.earliest u (by have := t₁.eligible; omega) t₁.active
    apply Nat.lt_of_not_ge
    intro hg
    have := t₁.earliest i hg g₁.active
    omega
  have offer : joint a₁ b₁ w := by
    have l := lx.active
    have r := rx.active
    simp only [joint, Bool.and_eq_true] at l r ⊢
    exact ⟨r.1, l.2⟩
  have := k₁.eligible
  have := k₂.eligible
  have := g₂.earliest w (by omega) offer
  omega

end Pinwheel.Collective.Greedy
