import Std

/-! Lengths of calendars that realize a prescribed map.
Work on the integer cover of the phase cycle. C counts strict rises
of the target and W counts positions where waiting is permitted. -/
namespace Pinwheel.Collective.Synthesis

abbrev Map := Int → Int

def Sorted (f : Map) := ∀ i j, i ≤ j → f i ≤ f j

def UnitSteps (c : Map) := ∀ j, c j ≤ c (j+1) ∧ c (j+1) ≤ c j + 1

def Period (k r : Int) (f : Map) := ∀ j, f (j+k) = f j+r

structure Model (k r m : Int) (f c w : Map) : Prop where
  positive : 0 < k
  order : Sorted f
  turn : Period k k f
  count : ∀ j, c (j+1) = c j + if f j < f (j+1) then 1 else 0
  rank : Period k r c
  unit : UnitSteps w
  waits : Period k m w

/-- One letter, expressed by its action on every position. -/
structure Date (k : Int) (w d : Map) : Prop where
  move : ∀ j, j ≤ d j ∧ d j ≤ j+1
  force : ∀ j, w (j+1) = w j → d j = j+1
  turn : Period k k d

def run (ds : List Map) (j : Int) := ds.foldl (fun x d => d x) j

def Realizes (k : Int) (w f : Map) (n : Nat) :=
  ∃ ds, ds.length = n ∧ (∀ d ∈ ds, Date k w d) ∧ run ds = f

structure Fits (f c w : Map) (n : Nat) : Prop where
  fast : ∀ j, f j ≤ j+n
  slow : ∀ i j, i ≤ j → w (f j+1)-w i ≤ c j-c i → (n : Int) ≤ f j-i-(c j-c i)

variable {f c w d : Map} {k r m i j z : Int} {n t : Nat}

theorem interval {P : Int → Prop} (start : P i) (step : ∀ x, i ≤ x → P x → P (x+1)) (le : i ≤ j) : P j := by
  obtain ⟨a,rfl⟩ := Int.le.dest le
  induction a
  · simpa using start
  rename_i a ih
  rw [show i + ↑(a+1) = i + (a : Int) + 1 by omega]
  exact step _ (by omega) (ih (by omega))

theorem UnitSteps.bound (u : UnitSteps c) (le : i ≤ j) : 0 ≤ c j-c i ∧ c j-c i ≤ j-i := by
  refine interval (P := fun x => 0 ≤ c x-c i ∧ c x-c i ≤ x-i) (by omega) ?_ le
  intro x _ ih
  have := u x
  omega

theorem UnitSteps.sorted (u : UnitSteps c) : Sorted c := by
  intro i j le
  have := u.bound le
  omega

theorem Model.cuts (a : Model k r m f c w) : UnitSteps c := by
  intro j
  rw [a.count]
  split <;> omega

theorem Model.gap (a : Model k r m f c w) (le : i ≤ j) : c j-c i ≤ f j-f i := by
  refine interval (P := fun x => c x-c i ≤ f x-f i) (by omega) ?_ le
  intro x _ ih
  have := a.order x (x+1) (by omega)
  rw [a.count]
  split <;> omega

theorem Model.flat (a : Model k r m f c w) (le : i ≤ j) (same : c i = c j) : f i = f j := by
  refine interval (P := fun x => x ≤ j → f i = f x) (fun _ => rfl) ?_ le (by omega)
  intro x lo ih hi
  have e := a.cuts.sorted _ _ lo
  have u := a.cuts.sorted (x+1) j hi
  have d := a.count x
  have b := a.order x (x+1) (by omega)
  have := ih (by omega)
  split at d <;> omega

theorem UnitSteps.previous (u : UnitSteps c) (le : i ≤ j) (lt : c i < c j) :
    ∃ l, i ≤ l ∧ l < j ∧ c l+1 = c j := by
  revert lt
  refine interval (P := fun x => c i < c x → ∃ l, i ≤ l ∧ l < x ∧ c l+1 = c x)
    (by intro h; omega) ?_ le
  intro x lo ih hd
  by_cases eq : c x = c (x+1)
  · obtain ⟨l,b,u₁,v⟩ := ih (by omega); exact ⟨l,b,by omega,by omega⟩
  have := u x
  exact ⟨x,lo,by omega,by omega⟩

theorem Date.sorted (a : Date k w d) : Sorted d := by
  intro i j le
  by_cases eq : i = j
  · rw [eq]; exact Int.le_refl _
  have := a.move i
  have := a.move j
  omega

/-- A lower bound forced by advancing a particle or switching to
the next strictly separated particle. -/
def Bound (c w : Map) (t : Nat) (j z : Int) : Prop :=
  ∃ i, i ≤ j ∧ z ≤ i+(c j-c i)+t ∧ w z-w i ≤ c j-c i

structure Trace (c w : Map) (n : Nat) (p : Nat → Map) : Prop where
  start : ∀ j, p 0 j = j
  apart : ∀ t, t ≤ n → ∀ i j, i ≤ j → c j-c i ≤ p t j-p t i
  move : ∀ t, t < n → ∀ j, p t j ≤ p (t+1) j ∧ p (t+1) j ≤ p t j+1
  force : ∀ t, t < n → ∀ j, w (p t j+1) = w (p t j) → p (t+1) j = p t j+1

variable {p : Nat → Map}

theorem Trace.pace (a : Trace c w n p) (ht : t ≤ n) (j) : j ≤ p t j ∧ p t j ≤ j+t := by
  induction t
  · simp [a.start]
  rename_i t ih
  have := ih (by omega)
  have := a.move t (by omega) j
  omega

theorem Bound.start (c w : Map) (t : Nat) (j : Int) : Bound c w t j j := by
  exact ⟨j, by omega, by omega, by omega⟩

theorem Bound.top (u : UnitSteps c) (e : Bound c w t j z) : z ≤ j+t := by
  obtain ⟨i,le,hi,_⟩ := e
  have := u.bound le
  omega

theorem Bound.lower (u : UnitSteps w) (e : Bound c w t j z) (le : i ≤ z) : Bound c w t j i := by
  obtain ⟨l,lo,hi,wit⟩ := e
  have := u.sorted _ _ le
  exact ⟨l,lo,by omega,by omega⟩

theorem Bound.fits (e : Bound c w n j z) (u : UnitSteps w) (ok : Fits f c w n) : z ≤ f j := by
  apply Int.le_of_not_gt
  intro bigger
  obtain ⟨i,le,hi,wit⟩ := e.lower u (show f j+1 ≤ z by omega)
  have := ok.slow i j le wit
  omega

theorem Trace.forced (a : Trace c w n p) (u : UnitSteps c) (v : UnitSteps w)
    (le : t ≤ n) (law : Bound c w t j z) : z ≤ p t j := by
  obtain ⟨i,h,distance,stops⟩ := law
  by_cases before : z ≤ i
  · have := a.pace le j; omega
  suffices ∀ t, t ≤ n → ∀ j, i ≤ j → z ≤ i+(c j-c i)+t → w z-w i ≤ c j-c i → z ≤ p t j from
    this t le j h distance stops
  refine interval (i := i) (P := fun x => ∀ t, t ≤ n → ∀ j, i ≤ j →
    x ≤ i+(c j-c i)+t → w x-w i ≤ c j-c i → x ≤ p t j) ?_ ?_ (by omega)
  · intro b b₀ y y₀ _ _; have := a.pace b₀ y; omega
  intro x lo ih b hb y hy dist count
  by_cases step : w (x+1) = w x ∧ 0 < b
  · have lb := ih (b-1) (by omega) y hy (by omega) (by omega)
    have move := a.move (b-1) (by omega) y
    have must := a.force (b-1) (by omega) y
    rw [Nat.sub_add_cancel step.2] at move must
    by_cases exactAt : p (b-1) y = x
    · have := must (by rw [exactAt]; exact step.1); omega
    omega
  have vw := v x
  have rising : c i < c y := by have := v.sorted _ _ lo; omega
  obtain ⟨l,left,right,cut⟩ := u.previous hy rising
  by_cases empty : b = 0
  · have := a.pace hb y; have := u.bound hy; omega
  have lower := ih b hb l left (by omega) (by omega)
  have apart := a.apart b hb l y (by omega)
  omega

variable {ds : List Map}

theorem append (ds es : List Map) (x) : run (ds++es) x = run es (run ds x) := by
  simp [run]

theorem sorted (ok : ∀ d ∈ ds, Date k w d) : Sorted (run ds) := by
  induction ds
  · exact fun _ _ h => h
  rename_i d ds ih
  have d₀ := ok d (by simp)
  have rest := ih fun a ha => ok a (by simp [ha])
  exact fun _ _ h => rest _ _ (d₀.sorted _ _ h)

theorem Model.trace (a : Model k r m f c w) (ok : ∀ d ∈ ds, Date k w d) (eq : run ds = f) :
    Trace c w ds.length (fun t => run (ds.take t)) := by
  have step (t) (lt : t < ds.length) (j) : run (ds.take (t+1)) j = ds[t] (run (ds.take t) j) := by
    rw [List.take_succ_eq_append_getElem lt, append]; rfl
  constructor
  · exact fun _ => rfl
  · intro t _ i j le
    have order := sorted (ds := ds.take t) (fun d hd => ok d (List.mem_of_mem_take hd))
    change c j-c i ≤ run (ds.take t) j - run (ds.take t) i
    refine interval (P := fun x => c x-c i ≤ run (ds.take t) x - run (ds.take t) i)
      (by omega) ?_ le
    intro y _ ih
    have next := order y (y+1) (by omega)
    rw [a.count]
    split
    · rename_i rise
      have ne : run (ds.take t) y ≠ run (ds.take t) (y+1) := by
        intro same
        have bad := congrArg (run (ds.drop t)) same
        rw [← append, ← append, List.take_append_drop, eq] at bad
        omega
      omega
    omega
  · intro t lt j; rw [step t lt]; exact (ok _ (List.getElem_mem lt)).move _
  intro t lt j forced
  rw [step t lt]
  exact (ok _ (List.getElem_mem lt)).force _ forced

theorem necessary (a : Model k r m f c w) (real : Realizes k w f n) : Fits f c w n := by
  obtain ⟨ds,rfl,ok,eq⟩ := real
  have tr := a.trace ok eq
  constructor
  · intro j; simpa [eq] using (tr.pace (Nat.le_refl _) j).2
  intro i j le cnt
  apply Int.le_of_not_gt
  intro early
  have bound : Bound c w ds.length j (f j+1) := ⟨i,le,by omega,cnt⟩
  have := tr.forced a.cuts a.unit (Nat.le_refl _) bound
  simp [eq] at this
  omega

end Pinwheel.Collective.Synthesis
