import Pinwheel.Collective.Cycle

/-! Which transformations of a guard's eligibility phase can an
arbitrary raw waveform induce? Exactly the orientation-preserving
ones, expressed by nondecreasing lifts around a finite cycle. -/
namespace Pinwheel.Collective.Cycle

structure Lift (p : Nat) (g : Nat → Nat) : Prop where
  order : ∀ i j, i ≤ j → g i ≤ g j
  period : ∀ i, g (i+p) = g i + p

def Oriented (p : Nat) (f : Nat → Nat) : Prop :=
  ∃ g, Lift p g ∧ ∀ i, i < p → f i = g i % p

def liftTick (p i : Nat) (b : Bool) := i + (p-1) + if !b && i%p == 0 then 1 else 0

def liftWord (p : Nat) (w : List Bool) (i : Nat) := w.foldl (liftTick p) i

variable {p i j : Nat} {g f : Nat → Nat}

private theorem stepOrder (h : i ≤ j) (p : Nat) (b : Bool) :
    liftTick p i b ≤ liftTick p j b := by
  by_cases eq : i = j
  · subst i; exact Nat.le_refl _
  unfold liftTick
  split <;> split <;> omega

private theorem stepPeriod (i p : Nat) (b : Bool) :
    liftTick p (i+p) b = liftTick p i b + p := by
  simp only [liftTick, Nat.add_mod_right]
  omega

theorem lift (p : Nat) (w : List Bool) : Lift p (liftWord p w) := by
  induction w
  · exact ⟨fun _ _ h => h, fun _ => rfl⟩
  rename_i b w ih
  constructor
  · exact fun _ _ h => ih.order _ _ (stepOrder h p b)
  intro i
  change liftWord p w (liftTick p (i+p) b) = liftWord p w (liftTick p i b) + p
  rw [stepPeriod, ih.period]

theorem reduces (pos : 0 < p) (i : Nat) (b : Bool) :
    tick p (i % p) b = liftTick p i b % p := by
  have bound := Nat.mod_lt i pos
  unfold liftTick
  rw [Nat.add_assoc, ← Nat.mod_add_mod]
  by_cases z : i % p = 0
  · cases b
    · simp [tick, z, Nat.sub_add_cancel pos]
    simp [tick, z, Nat.mod_eq_of_lt (show p-1 < p by omega)]
  simp [tick, z]
  rw [← Nat.mod_add_mod, show i%p + (p-1) = i%p-1+p by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (show i%p-1 < p by omega)]

theorem reducesWord (pos : 0 < p) (i : Nat) (w : List Bool) :
    act p w (i%p) = liftWord p w i % p := by
  induction w generalizing i
  · rfl
  rename_i b w ih
  rw [cons, reduces pos, ih]
  rfl

theorem necessary (pos : 0 < p) (w : List Bool) : Oriented p (act p w) := by
  refine ⟨liftWord p w, lift p w, fun i hi => ?_⟩
  simpa only [Nat.mod_eq_of_lt hi] using reducesWord pos i w

/-- Choose a cut of minimum displacement g i − i, avoiding signed
arithmetic even for a lift whose first value is zero. -/
private theorem cut (g : Nat → Nat) (pos : 0 < p) :
    ∃ m, m < p ∧ ∀ i, i < p → g m + i ≤ g i + m := by
  induction p
  · omega
  rename_i n ih
  by_cases zero : n = 0
  · subst n
    refine ⟨0, by decide, fun i h => ?_⟩
    obtain rfl : i = 0 := by omega
    exact Nat.le_refl _
  obtain ⟨m, bound, small⟩ := ih (by omega)
  by_cases h : g m + n ≤ g n + m
  · refine ⟨m, by omega, fun i hi => ?_⟩
    by_cases eq : i = n
    · exact eq.symm ▸ h
    exact small _ (by omega)
  refine ⟨n, by omega, fun i hi => ?_⟩
  by_cases eq : i = n
  · subst i; exact Nat.le_refl _
  have := small i (by omega)
  omega

def relative (g : Nat → Nat) (m i : Nat) := g (m+i) - g m

private theorem normalize {m : Nat} (lifted : Lift p g) (bound : m < p)
    (small : ∀ i, i < p → g m + i ≤ g i + m) : Forward p (relative g m) := by
  constructor
  · simp [relative]
  · intro i hi
    unfold relative
    by_cases low : m+i < p
    · have := small (m+i) low
      omega
    have := small (m+i-p) (by omega)
    have wrap := lifted.period (m+i-p)
    rw [Nat.sub_add_cancel (by omega)] at wrap
    omega
  · intro i hi
    have order := lifted.order (m+i) (m+p) (by omega)
    rw [lifted.period] at order
    unfold relative
    omega
  · intro i j ij _
    exact Nat.sub_le_sub_right (lifted.order _ _ (Nat.add_le_add_left ij m)) _

theorem plus {q : Nat} (hi : i < p) (r : q < p) :
    act p (on (p-i)) q = (q+i) % p := by
  by_cases low : q < p-i
  · rw [cross low (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [short p (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Rotate the input to the cut, merge forwards, rotate the
output by the image of the cut. -/
def compile (p : Nat) (g : Nat → Nat) (m : Nat) :=
  on m ++ sweep p (relative g m) (p-1) ++ on (p - (g m % p))

theorem sufficient (pos : 0 < p) (orient : Oriented p f) :
    ∃ w : List Bool, w.length < p*p + p ∧ ∀ i, i < p → act p w i = f i := by
  obtain ⟨g, lifted, values⟩ := orient
  obtain ⟨m, bound, small⟩ := cut g pos
  have forward := normalize lifted bound small
  refine ⟨compile p g m, ?_, ?_⟩
  · simp only [compile, List.length_append, duration forward (Nat.sub_le p 1)]
    have prod : (p-1)*p + p = p*p := by rw [← Nat.succ_mul, show (p-1).succ = p by omega]
    simp only [on, List.length_replicate]
    omega
  intro i hi
  have phase := closed (on m) hi
  rw [compile, append, append, swept forward (Nat.sub_le p 1) phase (by omega),
    plus (Nat.mod_lt _ pos) (Nat.mod_lt _ pos), Nat.mod_add_mod, Nat.add_mod_mod, values i hi]
  have step := lifted.order m (m + act p (on m) i) (by omega)
  rw [relative, Nat.sub_add_cancel step]
  by_cases first : i < m
  · rw [cross first (by omega), show m+(p+i-m)=i+p by omega, lifted.period, Nat.add_mod_right]
  rw [short p (by omega), Nat.add_sub_of_le (by omega)]

theorem classification (pos : 0 < p) :
    (∃ w, ∀ i, i < p → act p w i = f i) ↔ Oriented p f := by
  constructor
  · rintro ⟨w, eq⟩
    obtain ⟨g, h, acts⟩ := necessary pos w
    exact ⟨g, h, fun i hi => (eq i hi).symm.trans (acts i hi)⟩
  intro o
  obtain ⟨w, _, good⟩ := sufficient pos o
  exact ⟨w, good⟩

private theorem arc {x y : Nat} (small : x ≤ y) (near : y ≤ x+p) (pos : 0 < p) :
    x%p + (y-x) = y%p ∨ x%p + (y-x) = y%p + p := by
  have z : (x%p + (y-x)) % p = y%p := by rw [Nat.mod_add_mod, Nat.add_sub_of_le small]
  by_cases low : x%p + (y-x) < p
  · left; rwa [Nat.mod_eq_of_lt low] at z
  have := Nat.mod_lt x pos
  have k := @Nat.mod_eq_sub_mod (x%p + (y-x)) p (by omega)
  rw [Nat.mod_eq_of_lt (show x%p + (y-x) - p < p by omega)] at k
  omega

/-- Even an arbitrarily long raw word cannot exchange two adjacent
represented phases while fixing a third. Extra unused phases are allowed. -/
theorem noExchange {x y z : Nat} (a : x < y) (b : y < z) (c : z < p) (w : List Bool)
    (left : act p w x = y) (right : act p w y = x) (fixed : act p w z = z) : False := by
  have pos : 0 < p := by omega
  obtain ⟨g, h, eq⟩ := necessary pos w
  have xy := h.order x y (by omega)
  have yz := h.order y z (by omega)
  have top := h.order z (x+p) (by omega)
  rw [h.period] at top
  have first := arc xy (show g y ≤ g x + p by omega) pos
  have second := arc yz (show g z ≤ g y + p by omega) pos
  rw [eq x (by omega)] at left
  rw [eq y (by omega)] at right
  rw [eq z c] at fixed
  omega

end Pinwheel.Collective.Cycle
