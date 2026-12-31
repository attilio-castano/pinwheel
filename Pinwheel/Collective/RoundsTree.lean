import Pinwheel.Collective.RoundsAdjacent

/-! Public answers with arbitrary private encoders, worst-path length and at most r batches. -/
namespace Pinwheel.Collective.Rounds

variable {m q n r t i j k v b : Nat}
variable {c d e : Box} {a : Offers} {u x y : Row}

abbrev Pair := Offers → Offers → Prop
abbrev Region := Offers → Prop

/-- Every leaf must separate the pairs that require different answers.
    The transcript fixes later lengths, sender programs and termination. -/
inductive Solves (q : Nat) (different : Pair) : Nat → Nat → Region → Prop where
  | done {r k S} (clear : ∀ a a', S a → S a' → ¬ different a a') : Solves q different r k S
  | batch {r b k S} (ask : Poll b) (room : b ≤ k)
      (children : ∀ p, Solves q different r (k-b) (fun a => S a ∧ observe q ask a = p)) :
      Solves q different (r+1) k S

def Domain (m q n : Nat) (a : Offers) :=
  ∀ i, i < q → ∀ j, j < m → a i j < n

variable {D : Pair} {S : Region}

theorem lowerBound (sensitive : ∀ a a', Domain m q n a → Domain m q n a' →
    Adjacent m q a a' → D a a') (tree : Solves q D r k S) (ok : Valid m q n r c)
    (legal : ∀ a, c.fits m q r a → S a) (short : k < c.free.length) :
    mass m c.price ≤ k := by
  induction tree generalizing c
  · rename_i r k S clear
    apply Nat.le_of_not_lt
    intro many
    obtain ⟨a,d,ha,hd,step⟩ := neighbors ok (by omega) (by omega)
    exact clear a d (legal _ ha) (legal _ hd) (sensitive _ _
      (fun _ hi _ hj => ok.domain ha hi hj) (fun _ hi _ hj => ok.domain hd hi hj) step)
  rename_i r b k S ask room children ih
  obtain ⟨d,valid,used,spent,transcript⟩ := resolve ok ask
  have remaining := ih (on q ask d) valid
    (fun a ha => ⟨legal _ (transcript a ha).1,(transcript a ha).2⟩) (by omega)
  omega

theorem budget (sensitive : ∀ a a', Domain m q n a → Domain m q n a' →
    Adjacent m q a a' → D a a') (tree : Solves q D r k (Domain m q n))
    (room : span r t < n) : min q (m*t) ≤ k := by
  by_cases small : k < q
  · have ok := start (q := q) (m := m) room
    have few : k < (blank q t).free.length := by simpa [blank] using small
    have bill := lowerBound sensitive tree ok (fun _ inside _ hi _ hj => ok.domain inside hi hj) few
    simp only [blank,mass_const] at bill
    omega
  omega

theorem single (sensitive : ∀ a a', Domain m q n a → Domain m q n a' →
    Adjacent m q a a' → D a a') (tree : Solves q D 1 k (Domain m q n)) :
    min q (m*(n-1)) ≤ k := by
  by_cases empty : n=0
  · simp [empty]
  exact budget sensitive tree (by rw [span_one]; omega)

def Parity (m q : Nat) (a a' : Offers) :=
  ∃ x y, Top m q a x ∧ Top m q a' y ∧ mass m x % 2 ≠ mass m y % 2

theorem parity (tree : Solves q (Parity m q) r k (Domain m q n))
    (room : span r t < n) : min q (m*t) ≤ k := by
  apply budget _ tree room
  rintro a a' _ _ ⟨x,y,hx,hy,step⟩
  exact ⟨x,y,hx,hy,by omega⟩

theorem parityOnce (tree : Solves q (Parity m q) 1 k (Domain m q n)) :
    min q (m*(n-1)) ≤ k := by
  apply single _ tree
  rintro a a' _ _ ⟨x,y,hx,hy,step⟩
  exact ⟨x,y,hx,hy,by omega⟩

end Pinwheel.Collective.Rounds
