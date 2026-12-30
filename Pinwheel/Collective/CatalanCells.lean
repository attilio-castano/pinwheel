import Pinwheel.Collective.CatalanPlace

/-! One variable bit per threshold, including when a literal hold spans several dates. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {f g w : Map} {k b i j r s z : Int} {n t : Nat}

variable (a : Ready k b n w)

/-- The first date of the hold if the preceding position
cannot wait. Otherwise the last date. -/
def level (b : Int) (w : Map) (i j : Int) :=
  if w (b+i-j) = w (b+i-j-1) then i else j+1

noncomputable def Ready.date (i j : Int) := a.spot i j-b-level b w i j

def Ready.Covers (i j : Int) (t : Nat) (z : Int) :=
  b+t+j < a.spot i j ∧ a.spot i j ≤ b+t+i ∧ a.spot i j%k = z%k

def Ready.Bit (i j : Int) (t : Nat) (z : Int) :=
  a.date i j = t ∧ a.spot i j%k = z%k

theorem level.range (c : Cell k i j) (b w) : j < level b w i j ∧ level b w i j ≤ i := by
  have := c.lt
  unfold level; split <;> omega

theorem Ready.range (c : Cell k i j) : 0 ≤ a.date i j ∧ a.date i j < n := by
  have := level.range c b w
  have := a.spec c
  unfold date; omega

theorem Ready.covers (c : Cell k i j) (h : a.Bit i j t z) : a.Covers i j t z := by
  obtain ⟨dateEq,place⟩ := h
  have := level.range c b w
  unfold date at dateEq
  exact ⟨by omega,by omega,place⟩

theorem Ready.equal (c : Cell k i j) (d : Cell k r s) (e : rank b w i j = rank b w r s) :
    a.spot i j = a.spot r s := by
  obtain ⟨_,_,p,q⟩ := a.spec c
  obtain ⟨_,_,u,v⟩ := a.spec d
  rcases Int.lt_trichotomy (a.spot i j) (a.spot r s) with le | eq | ge
  · have := a.unit.sorted (a.spot i j+1) (a.spot r s) (by omega); omega
  · exact eq
  have := a.unit.sorted (a.spot r s+1) (a.spot i j) (by omega)
  omega

private theorem Ready.restrict (o : Rule k f) (c : Cell k i j)
    (active : f i ≤ j) (h : a.Covers i j t z) :
    ∃ r s, Cell k r s ∧ f r ≤ s ∧ a.Bit r s t z := by
  generalize eq : (i-j).toNat = u
  induction u using Nat.strongRecOn generalizing i j
  rename_i u ih
  obtain ⟨lo,hi,pos⟩ := h
  by_cases matchDate : a.date i j = t
  · exact ⟨i,j,c,active,matchDate,pos⟩
  unfold date level at matchDate
  have bottom := c.low
  have top := c.high
  split at matchDate
  · rename_i same
    have d : Cell k (i-1) j := ⟨bottom,by omega,by omega⟩
    have e : a.spot i j = a.spot (i-1) j := by
      apply a.equal c d
      unfold rank; rw [show b+(i-1)-j = b+i-j-1 by omega,same]
    have := o.mono (i-1) i (by omega) (by omega) top
    refine ih (i-1-j).toNat (by omega) d (by omega) ?_ rfl
    unfold Covers; rw [← e]; exact ⟨lo,by omega,pos⟩
  rename_i inc
  have d : Cell k i (j+1) := ⟨by omega,by omega,top⟩
  have e : a.spot i j = a.spot i (j+1) := by
    apply a.equal c d
    have := a.unit (b+i-j-1)
    rw [Int.sub_add_cancel] at this
    unfold rank; rw [show b+i-(j+1) = b+i-j-1 by omega]; omega
  refine ih (i-(j+1)).toNat (by omega) d (by omega) ?_ rfl
  unfold Covers; rw [← e]; exact ⟨by omega,hi,pos⟩

theorem Ready.direct (o : Rule k f) : a.frame.Hold f t z ↔
    ∃ i j, Cell k i j ∧ f i ≤ j ∧ a.Bit i j t z := by
  constructor
  · rintro ⟨i,j,c,active,span⟩; exact a.restrict o c active span
  rintro ⟨i,j,c,active,bit⟩
  exact ⟨i,j,c,active,a.covers c bit⟩

theorem Ready.same (c : Cell k i j) (d : Cell k r s)
    (v : a.Covers i j t z) (u : a.Covers r s t z) : a.spot i j = a.spot r s := by
  obtain ⟨lo,hi,p⟩ := v
  obtain ⟨low,high,q⟩ := u
  have := c.low; have := c.high; have := d.low; have := d.high
  have e := p.trans q.symm
  rcases Int.le_total (a.spot i j) (a.spot r s) with le | ge
  · have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e.symm
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this; omega
  have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at this; omega

/-- Among all literal clamps covering this bit, its assigned
one has the smallest i and the greatest j. -/
theorem Ready.extreme (c : Cell k i j) (d : Cell k r s)
    (v : a.Bit i j t z) (u : a.Covers r s t z) : i ≤ r ∧ s ≤ j := by
  have same := a.same c d (a.covers c v) u
  have eq := v.1
  have row := (a.spec c).2.2.1
  have col := (a.spec d).2.2.1
  have rankEq : rank b w i j = rank b w r s := by rw [← row,← col,same]
  obtain ⟨lo,hi,_⟩ := u
  unfold date level at eq
  split at eq
  · rename_i flat
    have gap := rank.gap a.unit b i (j+1) r s
    have step : rank b w i (j+1) = rank b w i j+1 := by
      unfold rank; rw [show b+i-(j+1) = b+i-j-1 by omega,← flat]; omega
    omega
  rename_i inc
  have gap := rank.gap a.unit b r s (i-1) j
  have step : rank b w i j = rank b w (i-1) j+1 := by
    have := a.unit (b+i-j-1)
    rw [Int.sub_add_cancel] at this
    unfold rank; rw [show b+(i-1)-j = b+i-j-1 by omega]; omega
  omega

theorem Ready.unique (c : Cell k i j) (d : Cell k r s)
    (v : a.Bit i j t z) (u : a.Bit r s t z) : i = r ∧ j = s := by
  have := a.extreme c d v (a.covers d u)
  have := a.extreme d c u (a.covers c v)
  omega

theorem Ready.read (o : Rule k f) (c : Cell k i j) (v : a.Bit i j t z) :
    a.frame.Hold f t z ↔ f i ≤ j := by
  rw [a.direct o]
  constructor
  · rintro ⟨r,s,d,hit,u⟩
    obtain ⟨rfl,rfl⟩ := a.unique c d v u
    exact hit
  exact fun hit => ⟨i,j,c,hit,v⟩

end Pinwheel.Collective.Catalan
