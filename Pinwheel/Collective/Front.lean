import Pinwheel.Collective.SynthesisBoundary

/-! The family above an ordered set of distinct reference trajectories. -/
namespace Pinwheel.Collective.Front

open Synthesis

variable {k m h b i j l r z B : Int} {w f g : Map} {n t : Nat}

abbrev Paths := Nat → Map

structure Lines (k h : Int) (n : Nat) (w : Map) (p : Paths) : Prop where
  positive : 0 < k
  turns : ∃ m, Period k m w
  ordered : ∀ t, t ≤ n → ∀ i j, 0 ≤ i → i < j → j < h →
    p t i < p t j ∧ p t j < p t i+k
  move : ∀ t, t < n → ∀ i, 0 ≤ i → i < h →
    p t i ≤ p (t+1) i ∧ p (t+1) i ≤ p t i+1
  wait : ∀ t, t < n → ∀ i, 0 ≤ i → i < h → p (t+1) i = p t i →
    w (p t i+1) = w (p t i)+1

structure Target (k h : Int) (n : Nat) (p : Paths) (f : Map) : Prop where
  fits : ∀ i, 0 ≤ i → i < h → p n i ≤ f i ∧ f i ≤ p 0 i+n
  order : ∀ i j, 0 ≤ i → i < j → j < h → f i ≤ f j ∧ f j ≤ f i+k

variable {p : Paths}

def wall (n : Nat) (f : Map) (t : Nat) (i : Int) := f i-n+t

def follow (p : Paths) (n : Nat) (f : Map) (t : Nat) (i : Int) :=
  max (p t i) (wall n f t i)

def Hold (k h : Int) (p : Paths) (n : Nat) (f : Map) (t : Nat) (x : Int) :=
  ∃ i, 0 ≤ i ∧ i < h ∧ p (t+1) i = p t i ∧ wall n f t i < p t i ∧ p t i%k = x%k

open Classical in
noncomputable def pulse (k h : Int) (p : Paths) (n : Nat) (f : Map) (t : Nat) (x : Int) :=
  if Hold k h p n f t x then x else x+1

noncomputable def word (k h : Int) (p : Paths) (n : Nat) (f : Map) :=
  (List.range n).map (pulse k h p n f)

theorem apart (lo : i < j) (hi : j < i+k) : i%k ≠ j%k := by
  intro e
  have same := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e.symm
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at same
  omega

theorem Lines.unique (a : Lines k h n w p) (time : t ≤ n)
    (lo : 0 ≤ i) (hi : i < h) (start : 0 ≤ j) (stop : j < h) (eq : p t i%k = p t j%k) : i = j := by
  rcases Int.lt_trichotomy i j with lt|e|gt
  · obtain ⟨u,v⟩ := a.ordered t time i j lo lt stop
    exact (apart u v eq).elim
  · exact e
  obtain ⟨u,v⟩ := a.ordered t time j i start gt hi
  exact (apart u v eq.symm).elim

theorem Lines.free (a : Lines k h n w p) (y : Target k h n p f) (time : t < n)
    (lo : 0 ≤ i) (hi : i < h) (caught : p t i ≤ wall n f t i) :
    ¬Hold k h p n f t (wall n f t i) := by
  rintro ⟨j,start,stop,_,active,eq⟩
  unfold wall at *
  rcases Int.lt_trichotomy i j with lt|e|gt
  · have := a.ordered t (by omega) i j lo lt stop
    have := y.order i j lo lt stop
    exact apart (by omega) (by omega) eq.symm
  · subst j; omega
  have := a.ordered t (by omega) j i start gt hi
  have := y.order j i start gt hi
  exact apart (by omega) (by omega) eq

theorem Lines.step (a : Lines k h n w p) (y : Target k h n p f) (time : t < n)
    (lo : 0 ≤ i) (hi : i < h) :
    pulse k h p n f t (follow p n f t i) = follow p n f (t+1) i := by
  have := a.move t time i lo hi
  unfold pulse follow
  by_cases caught : p t i ≤ wall n f t i
  · rw [Int.max_eq_right caught,if_neg (a.free y time lo hi caught)]
    unfold wall at *; omega
  have behind := Int.lt_of_not_ge caught
  rw [Int.max_eq_left (Int.le_of_lt behind)]
  split
  · rename_i active
    obtain ⟨j,u,v,wait,_,eq⟩ := active
    have := a.unique (by omega) lo hi u v eq.symm
    subst j; unfold wall at *; omega
  rename_i free
  have move : p (t+1) i ≠ p t i := fun e => free ⟨i,lo,hi,e,behind,rfl⟩
  unfold wall at *; omega

theorem Lines.play (a : Lines k h n w p) (y : Target k h n p f) (lo : 0 ≤ i) (hi : i < h) :
    run (word k h p n f) (p 0 i) = f i := by
  have fit := y.fits i lo hi
  have every (t : Nat) (ok : t ≤ n) :
      run ((List.range t).map (pulse k h p n f)) (p 0 i) = follow p n f t i := by
    induction t
    · simp [follow,wall,run]; omega
    rename_i t ih
    rw [List.range_succ,List.map_append]
    unfold run
    rw [List.foldl_append]
    have last := ih (by omega)
    unfold run at last
    rw [last]
    exact a.step y ok lo hi
  rw [word,every _ (by omega)]
  unfold follow wall; omega

theorem Lines.date (a : Lines k h n w p) (time : t < n) (f : Map) :
    Date k w (pulse k h p n f t) := by
  constructor
  · intro x; unfold pulse; split <;> omega
  · intro x force
    unfold pulse; split
    · rename_i hit
      obtain ⟨i,lo,hi,paused,_,res⟩ := hit
      have slot := a.wait t time i lo hi paused
      obtain ⟨m,reps⟩ := a.turns
      have eq (v : Int) : w (v+1)-w v = w (v%k+1)-w (v%k) := by
        have shift : v%k+(v/k)*k+1 = v+1 := by
          rw [Int.mul_comm,Int.emod_add_mul_ediv]
        rw [← shift,reps.right,reps.reduce v]
        omega
      have := eq (p t i)
      rw [res,← eq] at this
      omega
    rfl
  intro x
  have same : Hold k h p n f t (x+k) ↔ Hold k h p n f t x := by simp [Hold, Int.add_emod_right]
  unfold pulse
  split <;> split <;> first | omega | grind

theorem Lines.valid (a : Lines k h n w p) (f : Map) : ∀ q ∈ word k h p n f, Date k w q := by
  intro q h
  obtain ⟨t,lt,rfl⟩ := List.mem_map.mp h
  exact a.date (List.mem_range.mp lt) f

theorem word.length (k h p n f) : (word k h p n f).length = n := by
  simp [word]

end Pinwheel.Collective.Front
