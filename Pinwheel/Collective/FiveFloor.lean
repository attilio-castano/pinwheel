import Pinwheel.Collective.FiveGraph

/-! A potential on ordered pairs bounds the difference of remaining E
charges for every returning execution. Equality forces local equality. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback Feedback.Index Feedback.Rate

variable {p : Machine} {k i j c d : Nat} {s t : Bool} {r : Atlas}
variable {xs : Panel} {v w : List Bool}
variable {a b : Nat}

def Safe (p : Machine) (i j : Nat) (s t : Bool) :=
  p.next i s ≠ 0 → p.next j t ≠ 0 →
  p.bound (p.next i s) (p.next j t) ≠ 0 →
  p.bound i j ≠ 0 ∧ p.bill j t + p.bound i j ≤ p.bill i s + p.bound (p.next i s) (p.next j t)

def Checked (p : Machine) :=
  ∀ i j : Fin p.n,
    Safe p (i.val+1) (j.val+1) false false ∧
    Safe p (i.val+1) (j.val+1) false true ∧
    Safe p (i.val+1) (j.val+1) true true

structure Sound (p : Machine) : Prop where
  pos : 0 < p.n
  same : p.bound 1 1 = 4
  all : Checked p

def exactStep (p : Machine) (i j : Nat) (s t : Bool) :=
  p.bill j t + p.bound i j = p.bill i s + p.bound (p.next i s) (p.next j t)

theorem Sound.step (ok : Sound p)
    (a : 0 < i) (b : i ≤ p.n) (c : 0 < j) (d : j ≤ p.n)
    (ord : (t && s) = s) : Safe p i j s t := by
  obtain ⟨i,rfl⟩ : ∃ i', i = i'+1 := ⟨i-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j', j = j'+1 := ⟨j-1,by omega⟩
  have yes := ok.all ⟨i,by omega⟩ ⟨j,by omega⟩
  cases s <;> cases t
  · exact yes.1
  · exact yes.2.1
  · contradiction
  exact yes.2.2

theorem lower (ok : Sound p) (x : Path p i v c) (y : Path p j w d) (o : Below v w) :
    p.bound i j ≠ 0 ∧ d + p.bound i j ≤ c + 4 := by
  induction x generalizing j w d
  · obtain rfl := List.eq_nil_of_length_eq_zero o.1.symm
    cases y
    rw [ok.same]
    decide
  rename_i i s v c pos le after ih
  cases y
  · have := o.1
    simp at this
  rename_i j t w d a b following
  obtain ⟨bit,tail⟩ := o.tails
  obtain ⟨ne,bound⟩ := ih following tail
  obtain ⟨yes,h⟩ := ok.step pos le a b bit (Nat.ne_of_gt after.pos) (Nat.ne_of_gt following.pos) ne
  exact ⟨yes,by omega⟩

theorem equality (ok : Sound p) (left : Path p i (s::v) (p.bill i s+c))
    (right : Path p j (t::w) (p.bill j t+d))
    (l : Path p (p.next i s) v c) (r : Path p (p.next j t) w d)
    (o : Below (s::v) (t::w))
    (eq : p.bill j t+d+p.bound i j = p.bill i s+c+4) :
    exactStep p i j s t ∧ d+p.bound (p.next i s) (p.next j t) = c+4 := by
  obtain ⟨ne,future⟩ := lower ok l r o.tails.2
  obtain ⟨_,now⟩ := ok.step left.pos (left.le ok.pos) right.pos (right.le ok.pos)
    o.tails.1 (Nat.ne_of_gt l.pos) (Nat.ne_of_gt r.pos) ne
  unfold exactStep
  omega

end Pinwheel.Collective.Five
