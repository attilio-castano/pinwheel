import Pinwheel.Collective.SynthesisWord

/-! Counting strict changes, folding along a period and locating a fastest start. -/
namespace Pinwheel.Collective.Synthesis

variable {f c w : Map} {k r m i j z : Int} {n t : Nat}

private theorem rigid {g : Map} (step : ∀ x, g (x+1) = g x) (j) : g j = g 0 := by
  suffices haveEq : ∀ i j, i ≤ j → g j = g i by
    rcases Int.le_total 0 j with le | ge
    · exact haveEq _ _ le
    exact (haveEq _ _ ge).symm
  intro i j le
  refine interval (P := fun x => g x = g i) rfl ?_ le
  intro x _ e
  rw [step,e]

theorem Period.translate (p : Period k r c) (j b : Int) : c (j+b*k) = c j+b*r := by
  have h : ∀ x, c (j+(x+1)*k)-(x+1)*r = c (j+x*k)-x*r := by
    intro x
    rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul, ← Int.add_assoc,p]
    omega
  have := rigid (g := fun x => c (j+x*k)-x*r) h b
  simp at this
  omega

theorem Period.retreat (p : Period k r c) (j b : Int) : c (j-b*k) = c j-b*r := by
  have := p.translate j (-b)
  simpa [Int.neg_mul,Int.sub_eq_add_neg] using this

theorem Period.right (p : Period k r c) (j d : Int) : c (j+d*k+1) = c (j+1)+d*r := by
  rw [show j+d*k+1 = j+1+d*k by omega, p.translate]

theorem window (pos : 0 < k) (i j : Int) : ∃ b, i+b*k ≤ j ∧ j < i+b*k+k := by
  refine ⟨(j-i)/k,?_⟩
  have lo := Int.emod_nonneg (j-i) (by omega : k ≠ 0)
  have hi := Int.emod_lt_of_pos (j-i) pos
  have := Int.emod_add_mul_ediv (j-i) k
  rw [Int.mul_comm k] at this
  omega

private def total (e : Map) (a s : Int) : Nat → Int
  | 0 => 0
  | n+1 => total e a s n + e (a+n*s)

/-- Accumulate first differences, fixing the value at zero. -/
def tally (e : Map) (i : Int) :=
  total e 0 1 i.toNat - total e (-1) (-1) (-i).toNat

theorem tally.zero (e : Map) : tally e 0 = 0 := by
  rfl

theorem tally.next (e : Map) (i : Int) : tally e (i+1) = tally e i + e i := by
  unfold tally
  by_cases pos : 0 ≤ i
  · rw [show (i+1).toNat = i.toNat+1 by omega, show (-(i+1)).toNat = 0 by omega,
      show (-i).toNat = 0 by omega, total]
    simp [Int.toNat_of_nonneg pos,total]
  rw [show (-i).toNat = (-(i+1)).toNat+1 by omega, show i.toNat = 0 by omega,
    show (i+1).toNat = 0 by omega, total.eq_2]
  rw [show -1+↑(-(i+1)).toNat*(-1) = i by omega]
  omega

theorem tally.period {e : Map} (step : ∀ i, e (i+k) = e i) : Period k (tally e k) (tally e) := by
  intro i
  have same : ∀ x, tally e (x+1+k) - tally e (x+1) = tally e (x+k) - tally e x := by
    intro x
    rw [show x+1+k = x+k+1 by omega, tally.next, tally.next, step]
    omega
  have := rigid (g := fun x => tally e (x+k) - tally e x) same i
  rw [tally.zero, Int.zero_add] at this
  omega

def change (f : Map) (i : Int) : Int := if f i < f (i+1) then 1 else 0

def cuts (f : Map) := tally (change f)

structure Lift (k : Int) (f : Map) : Prop where
  order : Sorted f
  turn : Period k k f

structure Waits (k m : Int) (w : Map) : Prop where
  positive : 0 < k
  unit : UnitSteps w
  waits : Period k m w

structure Distance (f : Map) (d : Int) : Prop where
  upper : ∀ j, f j ≤ j+d
  hit : ∃ j, f j = j+d

variable {d : Int}

theorem Waits.model (a : Waits k m w) (b : Lift k f) : Model k (cuts f k) m f (cuts f) w := by
  refine ⟨a.positive,b.order,b.turn,tally.next (change f),tally.period ?_,a.unit,a.waits⟩
  intro i
  unfold change
  rw [show i+k+1 = i+1+k by omega,b.turn,b.turn]
  split <;> split <;> omega

theorem Model.lift (a : Model k r m f c w) : Lift k f := by
  exact ⟨a.order, a.turn⟩

theorem Model.calendar (a : Model k r m f c w) : Waits k m w := by
  exact ⟨a.positive, a.unit, a.waits⟩

theorem Distance.behind (a : Distance f d) (pos : 0 < k) (p : Period k k f) (j) :
    ∃ b, b ≤ j ∧ j < b+k ∧ f b = b+d := by
  obtain ⟨i,h⟩ := a.hit
  obtain ⟨x,lo,hi⟩ := window pos i j
  exact ⟨i+x*k,lo,hi,by rw [p.translate,h]; omega⟩

theorem Distance.lower (a : Distance f d) (pos : 0 < k) (l : Lift k f) (j) :
    j+d-(k-1) ≤ f j := by
  obtain ⟨b,lo,hi,hit⟩ := a.behind pos l.turn j
  have := l.order _ _ lo
  omega

private theorem peakOn (g : Map) (n : Nat) :
    ∃ b, 0 ≤ b ∧ b ≤ (n : Int) ∧ ∀ j, 0 ≤ j → j ≤ (n : Int) → g j ≤ g b := by
  induction n
  · exact ⟨0,by omega,by omega,fun j lo hi => by rw [show j = 0 by omega]; omega⟩
  rename_i n ih
  obtain ⟨b,lo,hi,best⟩ := ih
  by_cases wins : g b ≤ g ↑(n+1)
  · refine ⟨↑(n+1),by omega,by omega,?_⟩
    intro j low high
    by_cases last : j = ↑(n+1)
    · rw [last]; omega
    exact Int.le_trans (best j low (by omega)) wins
  refine ⟨b,lo,by omega,?_⟩
  intro j low high
  by_cases last : j = ↑(n+1)
  · rw [last]; omega
  exact best j low (by omega)

theorem Period.distance (p : Period k k f) (pos : 0 < k) : ∃ d, Distance f d := by
  obtain ⟨i,_,_,hi⟩ := peakOn (fun j => f j-j) (k-1).toNat
  refine ⟨f i-i,?_,i,by omega⟩
  intro j
  obtain ⟨b,lo,lt⟩ := window pos 0 j
  have := hi (j-b*k) (by omega) (by omega)
  rw [p.retreat] at this
  omega

theorem Distance.unique {e : Int} (h : Distance f d) (h' : Distance f e) : d = e := by
  obtain ⟨i,p⟩ := h.hit
  obtain ⟨j,q⟩ := h'.hit
  have := h.upper j
  have := h'.upper i
  omega

theorem run.period {ds : List Map} (valid : ∀ d ∈ ds, Date k w d) : Period k k (run ds) := by
  induction ds
  · exact fun _ => rfl
  rename_i d ds ih
  intro j
  change run ds (d (j+k)) = run ds (d j)+k
  rw [(valid d (by simp)).turn,ih (fun g h => valid g (List.mem_cons_of_mem _ h))]

end Pinwheel.Collective.Synthesis
