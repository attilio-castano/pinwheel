import Pinwheel.Collective.FlowQuietRace

/-! Price every Boolean question on the same reply schedule. The
source of the final table gets an arbitrary periodic waveform.
There are h ordinary replies and one fallback. The former cross
three independent taps, the latter two. Both see a fourth, independent
delay on the question. Coordinates start d ticks before the earliest
nominal reply. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Capacity

variable {d h i k t p n : Nat}

def span (d h i : Nat) := 3*d + 1 + if i = h then 0 else d

def possible (d h i origin t : Nat) :=
  ∃ a ≤ d, ∃ b ≤ d, ∃ c ≤ (if i=h then 0 else d), ∃ q ≤ d,
    t + q = d + origin + a + b + c

structure Layout (h p : Nat) where
  offset : Nat → Nat
  start : offset 0 = 0
  next : ∀ i ≤ h, offset i ≤ offset (i+1)
  wrap : offset (h+1) = p

variable (l : Layout h p)

def fits (d : Nat) := ∀ i ≤ h, l.offset i + span d h i ≤ l.offset (i+1)

def allQuestions (d : Nat) := ∀ test : Nat → Bool, ∃ line : Nat → Bool,
  ∀ i ≤ h, ∀ t, possible d h i (l.offset i) t → line (t%p) = test i

theorem window :
    possible d h i n t ↔ During t n (span d h i) := by
  unfold possible During span
  constructor
  · rintro ⟨a,m,b,r,c,s,q,u,e⟩
    omega
  rintro ⟨lo,hi⟩
  exact ⟨min d (t-n-d),by omega,min d (t-n-2*d),by omega,
    t-n-3*d,by omega,d-(t-n),by omega,by omega⟩

theorem increasing (a : i ≤ k) (b : k ≤ h+1) :
    l.offset i ≤ l.offset k := by
  induction a
  · exact Nat.le_refl _
  rename_i j _ ih
  exact Nat.le_trans (ih (by omega)) (l.next j (by omega))

theorem needed (many : h > 0) (all : allQuestions l d) : fits l d := by
  intro i a
  apply Nat.le_of_not_gt
  intro close
  obtain ⟨line,ok⟩ := all (fun j => decide (i=j))
  have u := ok i a (l.offset (i+1)) (window.mpr ⟨l.next i a,close⟩)
  have b (j : Nat) (v : j ≤ h) : line (l.offset j % p) = decide (i=j) := by
    exact ok j v _ (window.mpr ⟨Nat.le_refl _,by unfold span; omega⟩)
  by_cases e : i=h
  · subst i
    rw [l.wrap,Nat.mod_self] at u
    have y := b 0 (Nat.zero_le _)
    simp [l.start,Nat.ne_of_gt many] at y
    simp [y] at u
  have y := b (i+1) (by omega)
  simp [y] at u

theorem before (ok : fits l d) (a : i < k) (b : k ≤ h+1)
    (m : possible d h i (l.offset i) t) : t < l.offset k := by
  have u := (window.mp m).2
  exact Nat.lt_of_lt_of_le u (Nat.le_trans (ok i (by omega)) (increasing l a b))

theorem enough (ok : fits l d) : allQuestions l d := by
  classical
  intro test
  refine ⟨fun t => decide (∃ i ≤ h, possible d h i (l.offset i) t ∧ test i),?_⟩
  intro i h0 t m
  have bound := before l ok (Nat.lt_succ_of_le h0) (Nat.le_refl _) m
  rw [l.wrap] at bound
  rw [Nat.mod_eq_of_lt bound]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,n,y⟩
    rcases Nat.lt_trichotomy i j with a|a|a
    · exact False.elim ((Nat.not_lt_of_le (window.mp n).1) (before l ok a (by omega) m))
    · exact a.symm ▸ y
    exact False.elim ((Nat.not_lt_of_le (window.mp m).1) (before l ok a (by omega) n))
  exact fun y => ⟨i,h0,m,y⟩

theorem budget (ok : fits l d) :
    (4*d+1)*h + (3*d+1) ≤ p := by
  have sum (k : Nat) (b : k ≤ h) : (4*d+1)*k ≤ l.offset k := by
    induction k
    · simp
    rename_i k ih
    have step := ok k (by omega)
    rw [span,if_neg (by omega : k ≠ h)] at step
    rw [Nat.mul_succ]
    have prev := ih (by omega)
    omega
  have last := ok h (Nat.le_refl _)
  rw [l.wrap,span,if_pos rfl] at last
  have prev := sum h (Nat.le_refl _)
  omega

theorem capacity (many : h > 0) :
    (∃ schedule : Layout h p, allQuestions schedule d) ↔
      (4*d+1)*h + (3*d+1) ≤ p := by
  constructor
  · rintro ⟨s,y⟩
    exact budget s (needed s many y)
  intro room
  let u := fun i => if i ≤ h then (4*d+1)*i else p
  have sep (i : Nat) (a : i ≤ h) : u i + span d h i ≤ u (i+1) := by
    dsimp only [u]
    rw [if_pos a,span]
    rcases Nat.eq_or_lt_of_le a with m|m
    · subst i
      rw [if_pos rfl,if_neg (by omega : ¬h+1 ≤ h),Nat.add_zero]
      exact room
    rw [if_neg (by omega : i ≠ h),if_pos (show i+1 ≤ h from m),Nat.mul_succ]
    omega
  let s : Layout h p :=
    ⟨u,by simp [u],fun i a => Nat.le_trans (Nat.le_add_right _ _) (sep i a),if_neg (by omega : ¬h+1 ≤ h)⟩
  exact ⟨s,enough s sep⟩

/-- Seven rows and the forced wake-up must fit one 255-poll guard. -/
theorem room (ok : allQuestions l 2) (many : h > 0) (wake : 7*p+2 < 255) :
    h ≤ 3 ∧ (h=3 → 34 ≤ p ∧ p ≤ 36) := by
  have b := budget l (needed l many ok)
  omega

theorem extra (s : Layout 3 p) (wake : 7*p+3 < 255) :
    ¬allQuestions s 3 := by
  intro claim
  have b := budget s (needed s (by decide) claim)
  omega

theorem uniform (s : Layout 3 p) (ok : allQuestions s 2)
    (wake : 7*p+2 < 255) (pitch : p = 4*n) : p = 36 ∧ n = 9 := by
  have b := (room s ok (by decide) wake).2 rfl
  omega

end Capacity

end Pinwheel.Collective.Flow.Quiet
