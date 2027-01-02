import Pinwheel.Collective.DispatchFixed

/-! Exactly which distinctions must a static table preserve for later queries?
The encoder knows the table alone. The decoder knows the address input and query. -/
namespace Pinwheel.Collective.Flow.Return

namespace Observe

variable {ι ρ κ β : Type} {n m b : Nat} {address : ι → Fin n}
  {query : ρ → κ → β} {x y : Fin n → ρ}

/-- Codes for row behaviour under the allowed observations. -/
structure Classes (query : ρ → κ → β) (m : Nat) where
  label : ρ → Fin m
  row : Fin m → ρ
  full : ∀ i, label (row i) = i
  same : ∀ x y, label x = label y ↔ ∀ q, query x q = query y q

/-- A fixed number of bits, sent before either of the other inputs arrives. -/
structure Summary (address : ι → Fin n) (query : ρ → κ → β) (b : Nat) where
  write : (Fin n → ρ) → Admit.Message b
  read : ι → κ → Admit.Message b → β
  correct : ∀ x i q, read i q (write x) = query (x (address i)) q

def Same (address : ι → Fin n) (query : ρ → κ → β) (x y : Fin n → ρ) :=
  ∀ i q, query (x (address i)) q = query (y (address i)) q

variable (c : Classes query m)

theorem distinguish (reach : Function.Surjective address) :
    Same address query x y ↔ c.label ∘ x = c.label ∘ y := by
  constructor
  · intro h
    funext j
    obtain ⟨i,rfl⟩ := reach j
    exact (c.same _ _).mpr (h i)
  exact fun h i => (c.same _ _).mp (congrFun h (address i))

def shrink (pos : 0 < m) (w : Admit.Message b) : Fin (m^n) :=
  ⟨(Dispatch.unpack w).val % (m^n), Nat.mod_lt _ (Nat.pow_pos pos)⟩

theorem shrink_ok (pos : 0 < m) (space : m^n ≤ 2^b) (i : Fin (m^n)) :
    shrink pos (Admit.words b (i.castLE space)) = i := by
  apply Fin.ext
  simp [shrink,Dispatch.roundTrip,Nat.mod_eq_of_lt]

/-- Pack the classes jointly. The number of classes need not be a power of two. -/
def pack (address : ι → Fin n) (pos : 0 < m) (space : m^n ≤ 2^b) :
    Summary address query b := by
  let z := Dispatch.bundle n m pos
  refine ⟨fun x => Admit.words b ((z.put (c.label ∘ x)).castLE space),
    fun i q w => query (c.row (z.get (shrink pos w) (address i))) q,?_⟩
  intro x i q
  rw [shrink_ok,z.get_put]
  exact (c.same _ _).mp (c.full _) q

include c in
theorem necessary (pos : 0 < m) (reach : Function.Surjective address)
    (s : Summary address query b) : m^n ≤ 2^b := by
  let z := Dispatch.bundle n m pos
  apply Rounds.bitCost (p:=1) (fun i => Admit.binary (s.write (c.row ∘ z.get i)))
  intro i j h
  have w := Admit.binary_inj h
  have same : Same address query (c.row ∘ z.get i) (c.row ∘ z.get j) := by
    intro a q
    rw [←s.correct,←s.correct,w]
  have e := (distinguish c reach).mp same
  have keep (k : Fin (m^n)) : c.label ∘ (c.row ∘ z.get k) = z.get k := funext fun _ => c.full _
  rw [keep,keep] at e
  exact (z.put_get i).symm.trans ((congrArg z.put e).trans (z.put_get j))

include c in
theorem capacity (pos : 0 < m) (reach : Function.Surjective address) :
    Nonempty (Summary address query b) ↔ m^n ≤ 2^b := by
  exact ⟨fun ⟨s⟩ => necessary c pos reach s, fun h => ⟨pack c address pos h⟩⟩

end Observe

end Pinwheel.Collective.Flow.Return
