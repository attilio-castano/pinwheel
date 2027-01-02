import Pinwheel.Collective.CalendarNoise

/-! Every accepted triple can be realized by an actual joint bitmap.
Start with isolated slots and lengthen the last run as needed. -/
namespace Pinwheel.Collective.Feedback.Calendar.Counts

private def block (b : Bool) : Nat → List Bool
  | 0 => if b then [true] else [true,false]
  | n+1 => true :: block b n

private def fill (b : Bool) (n : Nat) : Nat → List Bool
  | 0 => block b n
  | r+1 => true :: false :: fill b n r

variable (b : Bool) (n r : Nat)

private theorem single : (block b n).length + b.toNat = n+2 ∧
    (block b n).count true = n+1 ∧ runs true (block b n) = 0 ∧
    runs false (block b n) = 1 ∧ last true (block b n) = b ∧ last false (block b n) = b := by
  induction n
  · cases b <;> decide +kernel
  rename_i n ih
  simp [block,runs,last,edge] at *
  grind

private theorem exactSize : (fill b n r).length + b.toNat = n+2*(r+1) ∧
    counts (fill b n r) = ⟨n+(r+1),r+1,b⟩ := by
  induction r
  · have h := single b n
    simp [fill,counts,h.1,h.2.1,h.2.2.2.1,h.2.2.2.2.2]
  rename_i r ih
  simp [counts,fill,runs,last,edge] at ih ⊢
  exact ⟨by omega,by omega,by omega,ih.2.2.2⟩

private theorem pad (xs : List Bool) :
    counts (List.replicate n false ++ xs) = counts xs := by
  induction n
  · rfl
  rename_i n ih
  rw [List.replicate_succ,List.cons_append]
  simpa [counts,last,runs,edge] using ih

variable {z : Counts} {k : Nat} {o x y : Int}

theorem attainable :
    z.Valid k ↔ ∃ xs : List Bool, xs.length = k ∧ counts xs = z := by
  constructor
  · intro ok
    suffices ∃ xs : List Bool, xs.length ≤ k ∧ counts xs = z by
      obtain ⟨xs,le,same⟩ := this
      exact ⟨List.replicate (k-xs.length) false ++ xs, by simp; omega, (pad _ xs).trans same⟩
    obtain ⟨n,r,b⟩ := z
    simp only [Valid] at ok
    cases r
    · have e : n = 0 := by omega
      subst n
      cases b
      · exact ⟨[],Nat.zero_le _,rfl⟩
      simp at ok
    rename_i r
    obtain ⟨size,done⟩ := exactSize b (n-(r+1)) r
    refine ⟨fill b (n-(r+1)) r,by omega,?_⟩
    rw [done,show n-(r+1)+(r+1) = n by omega]
  rintro ⟨xs,rfl,rfl⟩
  exact valid xs

/-- Acceptance means some length-k bitmap and a single time
origin explain all three observations within one tick each. -/
theorem inverse : checkTiming k o x y = some z ↔
    ∃ (xs : List Bool) (t : Int), xs.length = k ∧ counts xs = z ∧
      near 1 o t ∧ near 1 x (t+z.dc) ∧ near 1 y (t+z.de) := by
  rw [accepts]
  constructor
  · intro ok
    obtain ⟨xs,len,answer⟩ := attainable.mp ok.1
    obtain ⟨t,noise⟩ := (possible ok.1).mp ok
    exact ⟨xs,t,len,answer,noise⟩
  rintro ⟨xs,t,rfl,rfl,h⟩
  exact (possible (valid xs)).mpr ⟨t,h⟩

theorem hardware {a u c e : Nat} {p d : Program.StreamingReady.Program} {h : PairClock.Pair a p d}
    (ok : Result h u k z) (obs : Drain.Observed h u c e)
    (ref : near 1 o u) (leftStop : near 1 x (u+c : Nat)) (rightStop : near 1 y (u+e : Nat)) :
    checkTiming k o x y = some z := by
  obtain ⟨rfl,rfl⟩ := obs.unique ok.observed
  exact observed (check z k (ok.recover _ _ ok.observed)).1 ref
    (by simpa using leftStop) (by simpa using rightStop)

end Pinwheel.Collective.Feedback.Calendar.Counts
