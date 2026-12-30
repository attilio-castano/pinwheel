import Pinwheel.Collective.RateAtlas

/-! Comparing two words, rather than two executions of the same word.
If the low word is below the high one, the wired meet implements a
unanimous choice. Both programs must retain all five alternatives
for the price comparison. -/
namespace Pinwheel.Collective.Feedback

open Index Rate

def Below (u v : Word) := u.length = v.length ∧ mask v u = u

variable {u v w z : Word}

namespace Below

theorem same (u : Word) : Below u u := by
  induction u <;> simp_all [Below, mask]

theorem seq (a : Below u v) (b : Below w z) : Below (u++w) (v++z) := by
  refine ⟨by simp [a.1,b.1], ?_⟩
  unfold mask
  rw [List.zipWith_append a.1.symm]
  change mask v u ++ mask z w = _
  rw [a.2,b.2]

theorem tails {a b : Bool} (h : Below (a::u) (b::v)) : (b && a) = a ∧ Below u v := by
  simp only [Below, mask, List.zipWith_cons_cons, List.cons.injEq, List.length_cons, Nat.succ.injEq] at h ⊢
  exact ⟨h.2.1,h.1,h.2.2⟩

end Below

/-- Each row of the panel atlas has a label. Equal labels must have
the same E bill and successor label on every nonmerging edge. Prices
live on pairs of labels and are packed in three bits. -/
structure OrderPrice where
  n : Nat
  labels : Nat
  turns : Nat
  prices : Nat

namespace OrderPrice

variable (p : OrderPrice)

def label (i : Nat) := (p.labels >>> (7*i)) % 128
def record (i : Nat) (b : Bool) := p.turns >>> (11*(2*i+b.toNat))
def next (i : Nat) (b : Bool) := p.record i b % 256
def cost (i : Nat) (b : Bool) := p.record i b >>> 8 % 8
def rank (i j : Nat) := p.prices >>> (3*(p.n*i+j)) % 8

def edge (r : Atlas) (i : Nat) (b : Bool) :=
  let k := p.label i
  decide (k < p.n) &&
  (if (action [b] (r.row i)).Nodup then
    decide (p.next k b = p.label (r.target i b)+1) &&
    decide (p.cost k b = total true (r.row i) [b])
  else true)

def Fits (r : Atlas) := ∀ i : Fin r.n, ∀ b, p.edge r i b = true

def atMost (i j : Nat) (a b : Bool) :=
  let x := p.next i a
  let y := p.next j b
  x == 0 || y == 0 ||
    decide (p.cost j b + p.rank i j ≤ p.cost i a + p.rank (x-1) (y-1))

def Checked := ∀ i j : Fin p.n,
  (p.atMost i j false false && p.atMost i j false true &&
    p.atMost i j true true) = true

def Key (r : Atlas) (xs : Panel) (i : Nat) := i < r.n ∧ xs.Perm (r.row i)

def height (i j : Nat) := p.rank (p.label i) (p.label j)

variable {p : OrderPrice} {r : Atlas} {i j : Nat} {a b : Bool} {xs ys : Panel}

theorem step (ok : r.Verified) (fit : p.Fits r) (xi : Key r xs i)
    (sep : (action [a] xs).Nodup) :
    ∃ k, Key r (action [a] xs) k ∧ p.label i < p.n ∧
      p.next (p.label i) a = p.label k+1 ∧ p.cost (p.label i) a = total true xs [a] := by
  have image := xi.2.map (arrive [a])
  have live := image.nodup sep
  have h := ok ⟨_,xi.1⟩ a
  have m := fit ⟨_,xi.1⟩ a
  change (action [a] (r.row i)).Nodup at live
  simp only [Atlas.edge, edge, if_pos live, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at h m
  refine ⟨r.target i a, ⟨h.1.1, image.trans h.1.2⟩, m.1, m.2.1, ?_⟩
  rw [m.2.2]
  exact (Rate.permute _ xi.2).symm

theorem priced (ok : p.Checked) (low : (b && a) = a)
    (hi : i < p.n) (hj : j < p.n) {x y : Nat}
    (tx : p.next i a = x+1) (ty : p.next j b = y+1) :
    p.cost j b + p.rank i j ≤ p.cost i a + p.rank x y := by
  have h := ok ⟨_,hi⟩ ⟨_,hj⟩
  simp only [Bool.and_eq_true] at h
  have edge : p.atMost i j a b = true := by
    cases a <;> cases b
    · exact h.1.1
    · exact h.1.2
    · contradiction
    exact h.2
  simpa [atMost, tx, ty] using edge

theorem path (ok : r.Verified) (fit : p.Fits r) (bounded : p.Checked)
    (xi : Key r xs i) (yj : Key r ys j) (ordered : Below u v)
    (left : (action u xs).Nodup) (right : (action v ys).Nodup) :
    ∃ k m, Key r (action u xs) k ∧ Key r (action v ys) m ∧
      total true ys v + p.height i j ≤ total true xs u + p.height k m := by
  induction u generalizing v xs ys i j
  · obtain rfl := List.eq_nil_of_length_eq_zero ordered.1.symm
    refine ⟨i,j,?_,?_,?_⟩
    · simpa [action, show arrive [] = id from rfl] using xi
    · simpa [action, show arrive [] = id from rfl] using yj
    simp [total, Weight.bill, List.map_const']
  rename_i a u ih
  cases v
  · have := ordered.1
    simp at this
  rename_i b v
  obtain ⟨less, tail⟩ := Below.tails ordered
  rw [show a::u = [a]++u from rfl] at left ⊢
  rw [show b::v = [b]++v from rfl] at right ⊢
  obtain ⟨k, hx, si, tx, cx⟩ := step ok fit xi (survive left)
  obtain ⟨m, hy, sj, ty, cy⟩ := step ok fit yj (survive right)
  have fee := priced bounded less si sj tx ty
  rw [cy,cx] at fee
  rw [action_append] at left right
  obtain ⟨r₁,r₂,rx,ry,rest⟩ := ih hx hy tail left right
  rw [action_append, action_append, along, along]
  refine ⟨r₁, r₂, rx, ry, ?_⟩
  unfold height at rest ⊢
  omega

theorem iterate (ordered : Below u v) (lu : (action u xs).Perm xs)
    (hv : (action v xs).Perm xs) (n : Nat) :
    ∃ w z, Below w z ∧ (action w xs).Perm xs ∧ (action z xs).Perm xs ∧
      total true xs w = n*total true xs u ∧ total true xs z = n*total true xs v := by
  induction n
  · refine ⟨[],[],Below.same [],?_⟩
    simp [action, show arrive [] = id from rfl, total, Weight.bill, List.map_const']
  rename_i n ih
  obtain ⟨w,z,le,lw,hz,lc,hc⟩ := ih
  refine ⟨u++w,v++z,ordered.seq le,?_,?_,?_,?_⟩
  · rw [action_append]
    exact (lu.map (arrive w)).trans lw
  · rw [action_append]
    exact (hv.map (arrive z)).trans hz
  · rw [along, show total true (action u xs) w = total true xs w from Rate.permute _ lu, lc, Nat.succ_mul, Nat.add_comm]
  rw [along, show total true (action v xs) z = total true xs z from Rate.permute _ hv, hc, Nat.succ_mul, Nat.add_comm]

theorem monotone (ok : r.Verified) (fit : p.Fits r) (bounded : p.Checked)
    (xi : Key r xs i) (live : xs.Nodup) (ordered : Below u v)
    (lu : (action u xs).Perm xs) (hv : (action v xs).Perm xs) :
    total true xs v ≤ total true xs u := by
  obtain ⟨w,z,le,lw,hz,lc,hc⟩ := iterate ordered lu hv 8
  obtain ⟨k,m,_,_,fee⟩ := path ok fit bounded xi xi le (lw.symm.nodup live) (hz.symm.nodup live)
  have top : p.height k m < 8 := Nat.mod_lt _ (by decide)
  omega

/-- Keeping just the first four alternatives permits an increase. -/
theorem four_states :
    let panel := [0,1,2,3]
    let l := digits 19 0x714df
    let h := digits 19 0x7b6df
    Below l h ∧ (action l panel).isPerm panel = true ∧
    (action h panel).isPerm panel = true ∧
    total true panel l = 20 ∧ total true panel h = 21 := by
  unfold Below
  decide +kernel

end Pinwheel.Collective.Feedback.OrderPrice
