import Pinwheel.Collective.SelfClockFrame

/-! Full panels keep their active names even through an arbitrary number of holes in time. -/
namespace Pinwheel.Collective.SelfClock

variable {K i j a b d n r t s k x y z : Nat}
  {q u v : Option Nat} {c : Frame} {w l h : List Frame}
  {P Q : Nat → Option Nat}

def Separated (K : Nat) (P : Nat → Option Nat) :=
  ∀ i, i < K → ∀ j, j < K → P i = P j → i = j

def Named (K : Nat) (P : Nat → Option Nat) :=
  ∀ i, i < K → P i = none ∨ P i = some i

def after (K : Nat) (w : List Frame) (P : Nat → Option Nat) :=
  fun i => (run K (P i) w).1

def next (K : Nat) (c : Frame) (P : Nat → Option Nat) :=
  fun i => step K c (P i)

theorem Separated.pull (h : Separated K (after K w P)) : Separated K P := by
  intro i hi j hj e
  apply h i hi j hj
  simp [after,e]

theorem Separated.prev (h : Separated K (next K c P)) : Separated K P := by
  intro i hi j hj e
  apply h i hi j hj
  simp [next,e]

theorem off_only (p : Named K P) (s : Separated K (next K c P))
    (hi : i < K) (e : P i = none) (t : seek K c 0 = some j) : i = j := by
  have ⟨hj,_,gate,_⟩ := found t
  rcases p j hj with d|d
  · exact s.prev i hi j hj (e.trans d.symm)
  · exact s i hi j hj (by simp [next,e,d,step,t,gate])

theorem visible (hj : j < K) (a : c.gate j = true) (b : c.drive j = true) :
    ∃ k, seek K c 0 = some k := by
  apply Option.ne_none_iff_exists'.mp
  intro e
  have t := missed.mp e j hj (Nat.zero_le _)
  simp [forced,a,b] at t

theorem recapture (p : Named K P) (s : Separated K (next K c P))
    (hj : j < K) (a : c.gate j = true) (b : c.drive j = true) :
    next K c P j = some j := by
  rcases p j hj with e|e
  · obtain ⟨k,t⟩ := visible hj a b
    exact (show next K c P j = some k by simp [next,e,step,t]).trans
      (congrArg some (off_only p s hj e t).symm)
  · simp [next,e,step,a]

theorem Named.step (p : Named K P) (s : Separated K (next K c P)) :
    Named K (next K c P) := by
  intro i hi
  cases e : next K c P i
  · exact .inl rfl
  · rename_i j
    apply Or.inr
    apply congrArg some
    have t := e
    unfold next at t
    rcases p i hi with d|d <;> rw [d] at t
    · exact (off_only p s hi d t).symm
    rcases advance t with r|⟨_,hj,a,b⟩
    · exact r.symm
    · exact (s i hi j hj (e.trans (recapture p s hj a b).symm)).symm

theorem Named.run (p : Named K P) (s : Separated K (after K w P)) :
    Named K (after K w P) := by
  induction w generalizing P
  · exact p
  · rename_i c w ih
    change Separated K (after K w (next K c P)) at s
    exact ih (p.step s.pull) s

theorem Named.off (p : Named K P) (a : Named K Q)
    (cover : ∀ i, i < K → ∃ j, j < K ∧ Q i = P j)
    (hi : i < K) (d : P i = none) : Q i = none := by
  obtain ⟨j,hj,h⟩ := cover i hi
  rcases p j hj with e|e
  · exact h.trans e
  rcases a i hi with t|t
  · exact t
  have ne := Option.some.inj (t.symm.trans (h.trans e))
  exact h.trans (ne ▸ d)

theorem rigid (p : Named K P) (s : Separated K (after K w P))
    (cover : ∀ i, i < K → ∃ j, j < K ∧ after K w P i = P j)
    (hi : i < K) : after K w P i = P i := by
  have a := p.run s
  rcases p i hi with d|d
  · exact (p.off a cover hi d).trans d.symm
  rcases a i hi with t|t
  · obtain ⟨j,hj,e⟩ := cover i hi
    have b := e.symm.trans t
    have eq := s i hi j hj (t.trans (p.off a cover hj b).symm)
    exact e.trans (congrArg P eq.symm)
  · exact t.trans d.symm

theorem full {f : Nat → Nat} (s : ∀ i, i < K → ∀ j, j < K → f i = f j → i = j)
    (price : ∀ i, i < K → ∃ n, Maps K w i (f i) n)
    (hi : i < K) : f i = i := by
  have h : ∀ j, j < K → after K w some j = some (f j) := by
    intro j hj
    obtain ⟨n,a⟩ := price j hj
    exact congrArg Prod.fst a
  have d : Separated K (after K w some) := by
    intro j hj k hk e
    exact s j hj k hk (Option.some.inj ((h j hj).symm.trans (e.trans (h k hk))))
  exact Option.some.inj ((h i hi).symm.trans
    (((show Named K some from fun _ _ => .inr rfl).run d i hi).resolve_left (by simp [h i hi])))

end Pinwheel.Collective.SelfClock
