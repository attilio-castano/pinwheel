import Pinwheel.Collective.CoveragePaths

/-! A certificate bounds all schedules, regardless of length.
A row claims a bound for a subset of paths. At every possible
next slot either a collision persists forever, or a weaker test
applies to the suffix. A rank of zero rules out all completions.
Positive ranks are shifted by eight to admit negative excess. -/
namespace Pinwheel.Collective.Feedback.Density

def decodeMark (n : Nat) : Mark :=
  ⟨n.testBit 6, n.testBit 7, n%64, n.testBit 8, (n >>> 9)%4⟩

def decodeShift (n : Nat) : Shift := ⟨n.testBit 0,n.testBit 1,n.testBit 2⟩

def Cell.id : Cell → Nat
  | .zero => 0
  | .one => 1
  | .ask => 2

def Cell.ofId (i : Nat) : Cell := if i = 0 then .zero else if i = 1 then .one else .ask

structure Row where
  rank : Nat
  quota : Nat
  paths : List Mark
  choices : Nat

def unpack (z : Nat) : Row :=
  let n := (z >>> 8)%32
  ⟨z%32, (z >>> 5)%8, (List.range n).map fun i => decodeMark (z >>> (64+11*i)), z >>> 13⟩

def Row.next (s : Row) (a : Cell) := s.choices >>> (16*a.id)
def Row.dest (s : Row) (a : Cell) := (s.next a)%8192
def Row.flip (s : Row) (a : Cell) := decodeShift ((s.next a) >>> 13)

structure Book where
  size : Nat
  data : Nat

def Book.row (b : Book) (i : Nat) := unpack ((b.data >>> (288*i)) % 2^288)

def pair (i j : Nat) := i*(71-i)/2+j-(i+1)

def Row.CanStop (p : Mode) (s : Row) :=
  s.rank + bonus p s.quota ≥ 8 ∨
    ¬ (∀ m ∈ s.paths, ∀ n ∈ s.paths, agrees p m n)
deriving Decidable

def Checks (b : Book) (p : Mode) (s : Row) (a : Cell) :=
  let after := layer p s.paths a
  let j := s.dest a
  let u := b.row j
  ¬ Allowed p after ∨
    (j < b.size ∧
      (u.rank = 0 ∨ (0 < s.rank ∧ u.rank + 3*a.query.toNat ≤ s.rank + cost p ∧
        u.quota ≤ s.quota-a.query.toNat)) ∧
      ∀ m ∈ u.paths, m ∈ after.map (rename (s.flip a)))
deriving Decidable

def Valid (b : Book) (p : Mode) :=
  ∀ i : Fin b.size, Row.CanStop p (b.row i) ∧
    ∀ a : Fin 3, Checks b p (b.row i) (Cell.ofId a)

def Roots (b : Book) (p : Mode) :=
  ∀ i j : Fin 36, i.val < j.val →
    let row := b.row (pair i j)
    pair i j < b.size ∧ row.paths = starts i j ∧
    row.rank ≤ 8+credit p ∧ row.quota ≤ initial p

def Budget (p : Mode) (s : Row) (w : List Cell) :=
  0 < s.rank ∧ 3*w.count .ask + 8 ≤
    cost p * w.length + s.rank + bonus p (s.quota-w.count .ask)

variable {b : Book} {p : Mode} {w : List Cell} {s : Row}

theorem bonus_le (p : Mode) {m n : Nat} (le : m ≤ n) : bonus p m ≤ bonus p n := by
  have := Nat.mul_le_mul_left (cost p) le
  unfold bonus
  omega

theorem empty (c : Row.CanStop p s) (good : Good p s.paths []) : Budget p s [] := by
  have := c.resolve_right (fun bad => bad good)
  simp [Budget]
  unfold bonus at *
  omega

theorem checks (ok : Valid b p) (i : Nat) (hi : i < b.size) (a : Cell) :
    Checks b p (b.row i) a := by
  cases a
  · exact (ok ⟨i,hi⟩).2 0
  · exact (ok ⟨i,hi⟩).2 1
  exact (ok ⟨i,hi⟩).2 2

theorem pay {u : Row} {a : Cell} (payable :
    u.rank = 0 ∨ (0 < s.rank ∧ u.rank + 3*a.query.toNat ≤ s.rank + cost p ∧
      u.quota ≤ s.quota-a.query.toNat)) (rest : Budget p u w) :
    Budget p s (a::w) := by
  obtain ⟨positive,le⟩ := rest
  obtain ⟨up,step,fewer⟩ := payable.resolve_left (by omega)
  have total : (a::w).count .ask = w.count .ask + a.query.toNat := by
    cases a <;> simp [Cell.query]
  have less := bonus_le p (show u.quota-w.count .ask ≤ s.quota-(a::w).count .ask by omega)
  unfold Budget
  rw [List.length_cons,Nat.mul_succ,total] at *
  omega

theorem checked (ok : Valid b p) (i : Nat) (hi : i < b.size)
    (contract : Good p (b.row i).paths w) : Budget p (b.row i) w := by
  induction w generalizing i
  · exact empty (ok ⟨i,hi⟩).1 contract
  rename_i a w ih
  have rest : Good p (layer p (b.row i).paths a) w := contract
  obtain ⟨dest,fee,sub⟩ := (checks ok i hi a).resolve_left (fun bad => bad rest.allowed)
  exact pay fee (ih _ dest ((rest.rename _).sub sub))

theorem bound (roots : Roots b p) (ok : Valid b p)
    {i j : Nat} (si : i < 36) (sj : j < 36) (contract : Claims p i j w) :
    3*w.count .ask ≤ cost p * w.length + credit p + bonus p (initial p - w.count .ask) := by
  obtain ⟨pos,init,rank,quota⟩ :=
    roots ⟨min i j,by omega⟩ ⟨max i j,by omega⟩ (by have := contract.distinct; dsimp; omega)
  have beginAt : Claims p (min i j) (max i j) w := by
    rcases Nat.le_total i j with h|h
    · rwa [Nat.min_eq_left h,Nat.max_eq_right h]
    rw [Nat.min_eq_right h,Nat.max_eq_left h]
    exact contract.swap
  obtain ⟨_,le⟩ := checked ok _ pos (w := w) (by rw [init]; exact beginAt)
  have more := bonus_le p (Nat.sub_le_sub_right quota (w.count .ask))
  omega

end Pinwheel.Collective.Feedback.Density
