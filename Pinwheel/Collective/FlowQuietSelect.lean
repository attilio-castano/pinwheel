import Pinwheel.Collective.FlowQuietVote

/-! Sample all grants at one of seven strobes. Use the
first vacancy to select a row shared by three private columns.
Finish even the unselected responders at a forced wake-up. -/
namespace Pinwheel.Collective.Flow.Quiet

open Return Line

structure Join where
  left : Route Edit.left
  right : Route Edit.right
  clock : Lag

def strobe (d : Lag) (t : Nat) := ∃ j ≤ 6, t = slot (j+1) + d.val

def vacancy (p : Join) (a b t : Nat) :=
  strobe p.clock t ∧ ¬offered p.left a.testBit t ∧ ¬offered p.right b.testBit t

def Join.vacant (p : Join) (a b : Nat) :=
  Parallel.vacant 6 p.left.edge p.right.edge (p.left.allow a.testBit) (p.right.allow b.testBit)

def Join.firstJob (p : Join) (a b : Nat) :=
  Search.job 6 p.left.edge p.right.edge (p.left.allow a.testBit) (p.right.allow b.testBit)

def Join.assigned (p : Join) (a b : Nat) (book : List Nat) :=
  Search.bookAt book (p.firstJob a b)

def Join.answer (p : Join) (a b : Nat) (book : List Nat) (mask : Nat) :=
  mask.testBit (p.assigned a b book)

def first (p : Join) (a b : Nat) := slot (p.firstJob a b + 1) + p.clock.val

variable {j k a b t v i : Nat} (p : Join)

theorem Join.found : p.firstJob a b ≤ 6 ∧ Least (p.vacant a b) (p.firstJob a b) := by
  exact Search.vacancy

theorem align (j : Nat) :
    vacancy p a b (slot (j+1) + p.clock.val) ↔ j ≤ 6 ∧ p.vacant a b j := by
  have s : strobe p.clock (slot (j+1) + p.clock.val) ↔ j ≤ 6 := by
    unfold strobe slot
    constructor
    · rintro ⟨k,l,y⟩
      omega
    exact fun h => ⟨j,h,rfl⟩
  unfold vacancy
  have h : p.clock.val ≤ 2 := by omega
  rw [s,vote _ _ h,vote _ _ h]
  rfl

theorem gap : Hit (vacancy p a b) 292 219 (first p a b) := by
  obtain ⟨le,atJob,early⟩ := p.found (a:=a) (b:=b)
  refine ⟨?_,?_,(align p _).mpr ⟨le,atJob⟩,?_⟩
  · unfold first slot
    omega
  · unfold first slot
    omega
  intro t _ hi m
  obtain ⟨j,_,rfl⟩ := m.1
  apply early j _ ((align p j).mp m).2
  unfold first slot at hi
  omega

/-- Seven rows. LOW lasts one more tick in odd rows.
The trailing LOW after each even row repeats the previous bit. -/
def window (j t : Nat) :=
  During t (295+36*j) 35 ∨
  (j%2=1 ∧ (t = 330+36*j ∨ t = 366+36*j))

def veto (bit : Nat → Bool) (t : Nat) :=
  ∃ j ≤ 6, window j t ∧ bit j = false

structure Crew where
  job : Lag
  column : Lag
  force : Lag
  reply : Lag

def asked (s : Crew) (v : Nat) := v+5+s.job.val
def force (s : Crew) := 549+s.force.val

def contact (s : Crew) (bit : Nat → Bool) (v t : Nat) :=
  (During t (asked s v) 4 ∨ During t (force s) 4) ∧ ¬veto bit (t-s.column.val)

def pick (s : Crew) (bit : Nat → Bool) (j v : Nat) :=
  if bit j then asked s v else force s

variable (s : Crew) (bit : Nat → Bool) {d : Lag}

theorem storage (h : j ≤ 6) (atRow : v = slot (j+1) + d.val)
    (touch : During t (asked s v) 4) :
    veto bit (t-s.column.val) ↔ bit j = false := by
  have y (k : Nat) : window k (t-s.column.val) ↔ j = k := by
    unfold window During
    unfold During asked at touch
    unfold slot at atRow
    omega
  simp only [veto,y]
  grind

theorem released (lo : force s ≤ t) : ¬veto bit (t-s.column.val) := by
  rintro ⟨k,b,w,_⟩
  unfold window During at w
  unfold force at lo
  omega

theorem responder (h : j ≤ 6) (atRow : v = slot (j+1) + d.val) :
    Hit (contact s bit v) 297 255 (pick s bit j v) := by
  have order : 297 ≤ asked s v ∧ asked s v < force s ∧ force s < 297+255 := by
    unfold asked force
    unfold slot at atRow
    omega
  unfold pick
  split
  · rename_i yes
    have here : During (asked s v) (asked s v) 4 := ⟨Nat.le_refl _,by omega⟩
    refine ⟨order.1,by omega,⟨Or.inl here,?_⟩,?_⟩
    · simp [storage s bit h atRow here,yes]
    rintro t _ hi ⟨time,_⟩
    unfold During at time
    omega
  rename_i no
  refine ⟨by omega,order.2.2,⟨Or.inr ⟨Nat.le_refl _,by omega⟩,released s bit (Nat.le_refl _)⟩,?_⟩
  rintro t _ hi ⟨time,clear⟩
  rcases time with w|w
  · exact clear ((storage s bit h atRow w).mpr (by simpa using no))
  exact (Nat.not_le_of_lt hi) w.1

end Pinwheel.Collective.Flow.Quiet
