import Pinwheel.Collective.RoundsBudget

/-! After a transcript, some parties have fixed inputs. The rest have a range of private offers. -/
namespace Pinwheel.Collective.Rounds

variable {m q n r t i j k v b : Nat}

structure Box where
  free : List Nat
  bids : Offers
  floor : Row
  price : Row

def Single (m : Nat) (cap u : Row) :=
  u = zero ∨ ∃ j v, j < m ∧ v ≤ cap j ∧ u = unit j v

def Box.cap (c : Box) (r : Nat) : Row := fun j => c.floor j + span r (c.price j)

def Box.fits (c : Box) (m q r : Nat) (a : Offers) :=
  ∀ i, i < q → (i ∈ c.free → Single m (c.cap r) (a i)) ∧
    (i ∉ c.free → a i = c.bids i)

structure Valid (m q n r : Nat) (c : Box) : Prop where
  distinct : c.free.Nodup
  limit : ∀ i ∈ c.free, i < q
  cap : ∀ j, j < m → c.cap r j < n
  fixed : ∀ i, i < q → i ∉ c.free → ∀ j, j < m → c.bids i j ≤ c.floor j
  peak : ∀ j, j < m → 0 < c.floor j → ∃ i, i < q ∧ i ∉ c.free ∧ c.bids i j = c.floor j

def blank (q t : Nat) : Box := ⟨List.range q, fun _ => zero, zero, fun _ => t⟩

variable {c d e : Box} {a : Offers} {u x y : Row}

theorem start (h : span r t < n) : Valid m q n r (blank q t) := by
  constructor <;> simp [blank,Box.cap,zero,List.nodup_range,h]

theorem Single.mono (h : Single m x u) (le : ∀ j, j < m → x j ≤ y j) : Single m y u := by
  rcases h with a | ⟨j,v,lo,cap,eq⟩
  · exact Or.inl a
  exact Or.inr ⟨j,v,lo,Nat.le_trans cap (le j lo),eq⟩

theorem Single.low (h : Single m x u) : u j ≤ x j := by
  rcases h with rfl | ⟨k,v,lo,cap,rfl⟩
  · exact Nat.zero_le _
  by_cases eq : j=k <;> simp [unit,set,eq,zero,cap]

theorem Valid.domain (h : Valid m q n r c) (inside : c.fits m q r a) (hi : i < q) (hj : j < m) :
    a i j < n := by
  apply Nat.lt_of_le_of_lt _ (h.cap j hj)
  by_cases free : i ∈ c.free
  · exact ((inside i hi).1 free).low
  rw [(inside i hi).2 free]
  exact Nat.le_trans (h.fixed i hi free j hj) (Nat.le_add_right _ _)

end Pinwheel.Collective.Rounds
