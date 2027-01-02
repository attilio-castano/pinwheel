import Pinwheel.Collective.DeadlinePeak

/-! A necessary condition for any decoder of the first affine timestamp. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}

def Legal (A m : Nat) (gs : List Nat) :=
  gs.length = m ∧ ∀ d ∈ gs, A < d ∧ d ≤ A+m+1

def Apart (g x y : Nat) := x+g ≤ y ∨ y+g ≤ x

/-- Channel zero can act as a fixed reference. Each other one sees
    only its cumulative count. The origins can be completely arbitrary. -/
structure Clocks (A m : Nat) where
  p : Nat → Nat
  rate : Nat → Nat
  time : List Nat → Nat
  before : ∀ gs i, i ≤ m → time gs ≤ p i + rate i * ready (A+i) gs
  source : ∀ gs, ∃ i, i ≤ m ∧ time gs = p i + rate i * ready (A+i) gs

variable {c : Clocks A m}

def Counts (c : Clocks A m) (g : Nat) := ∀ gs us r,
  Legal A m gs → Legal A m us → ¬ Serve A m gs r → Serve A m us r →
  Apart g (c.time gs) (c.time us)

def Labels (c : Clocks A m) (g : Nat) := ∀ gs us i j,
  Legal A m gs → Legal A m us → Last (lack A gs) m i → Last (lack A us) m j →
  0 < lack A gs i → 0 < lack A us j → i ≠ j → Apart g (c.time gs) (c.time us)

def late (A i : Nat) (gs : List Nat) := (A+i+1)::gs
def early (A i : Nat) (gs : List Nat) := (A+i)::gs

theorem later (A i k : Nat) (gs : List Nat) :
    ready (A+k) (late A i gs) = ready (A+k) gs + if i < k then 1 else 0 := by
  simp only [late,ready,List.countP_cons,decide_eq_true_eq]
  split <;> split <;> omega

theorem sooner (A i k : Nat) (gs : List Nat) :
    ready (A+k) (early A i gs) = ready (A+k) gs + if i ≤ k then 1 else 0 := by
  simp [early,ready,List.countP_cons]

theorem Clocks.force (pos : 0 < g) (separate : Apart g (c.time (late A i gs)) (c.time (early A i gs)))
    (other : j ≠ i) (bound : j ≤ m) :
    c.p i + c.rate i * ready (A+i) gs + g ≤ c.p j + c.rate j * ready (A+j) (late A i gs) := by
  have equal : ∀ k, k ≠ i → ready (A+k) (late A i gs) = ready (A+k) (early A i gs) := by
    intro k ne
    rw [later,sooner]
    split <;> split <;> omega
  have diff : c.time (late A i gs) + g ≤ c.time (early A i gs) := by
    rcases separate with less|more
    · exact less
    obtain ⟨k,hi,e⟩ := c.source (early A i gs)
    have le := c.before (late A i gs) k hi
    by_cases same : k=i
    · subst k
      rw [later,if_neg (by omega),Nat.add_zero] at le
      rw [sooner,if_pos (by omega),Nat.mul_succ] at e
      omega
    rw [equal k same] at le
    omega
  obtain ⟨k,hi,e⟩ := c.source (late A i gs)
  have same : k=i := by
    apply Classical.byContradiction
    intro ne
    rw [equal k ne] at e
    have := c.before (early A i gs) k hi
    omega
  subst k
  rw [later,if_neg (by omega),Nat.add_zero] at e
  rw [equal _ other,← e]
  exact Nat.le_trans diff (c.before _ _ bound)

end Pinwheel.Collective.Deadline
