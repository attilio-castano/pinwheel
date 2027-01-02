import Pinwheel.Collective.SynthesisCycle

/-! One representative for each final residue. These trajectories must always be separate. -/
namespace Pinwheel.Collective.Synthesis

variable {f c w : Map} {k r m i j z : Int} {n t : Nat}

def positions (k : Int) := (List.range k.toNat).map Int.ofNat

def edge (k : Int) (f : Map) := (positions k).filter (fun i => decide (f i < f (i+1)))

def Separate (k : Int) (xs : List Int) (x : Map) :=
  ∀ i ∈ xs, ∀ j ∈ xs, x i % k = x j % k → i = j

variable {x y : Map} {xs : List Int}

theorem positions.mem : i ∈ positions k ↔ 0 ≤ i ∧ i < k := by
  simp [positions]
  constructor
  · rintro ⟨j,lo,rfl⟩; omega
  intro h
  exact ⟨i.toNat, by omega, by omega⟩

theorem positions.once (k) : (positions k).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne eq => ne (Int.ofNat_inj.mp eq)) List.nodup_range

theorem edge.mem : i ∈ edge k f ↔ 0 ≤ i ∧ i < k ∧ f i < f (i+1) := by
  simp [edge,positions.mem,and_assoc]

theorem edge.once (k f) : (edge k f).Nodup := by
  exact (positions.once k).filter _

theorem Period.reduce (p : Period k r f) (j : Int) : f j = f (j%k)+(j/k)*r := by
  rw [← p.translate,Int.mul_comm (j/k),Int.emod_add_mul_ediv]

theorem Period.residue (p : Period k k f) (eq : i%k = j%k) : f i%k = f j%k := by
  rw [p.reduce i,p.reduce j,Int.add_mul_emod_self_right,Int.add_mul_emod_self_right,eq]

theorem Separate.before (p : Period k k y) (h : Separate k xs (fun i => y (x i))) : Separate k xs x := by
  intro i hi j hj eq
  exact h i hi j hj (p.residue eq)

theorem edge.distinct (l : Lift k f) (hi : i ∈ edge k f) (hj : j ∈ edge k f) (lt : i < j) :
    f i%k ≠ f j%k := by
  intro eq
  obtain ⟨_,_,cut⟩ := mem.mp hi
  obtain ⟨_,_,next⟩ := mem.mp hj
  have := l.order (i+1) j (by omega)
  have far := l.order (j+1) (i+k) (by omega)
  rw [l.turn] at far
  have zero := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq.symm
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at zero
  omega

theorem edge.separate (l : Lift k f) : Separate k (edge k f) f := by
  intro i hi j hj eq
  rcases Int.lt_trichotomy i j with small | same | big
  · exact (distinct l hi hj small eq).elim
  · exact same
  exact (distinct l hj hi big eq.symm).elim

theorem edge.all (pos : 0 < k) (p : Period k k f) (q : Period k k x)
    (keep : ∀ i ∈ edge k f, x i = f i) (cut : f i < f (i+1)) : x i = f i := by
  obtain ⟨b,lo,hi⟩ := window pos 0 i
  have e : i-b*k ∈ edge k f := by
    rw [mem]
    refine ⟨by omega,by omega,?_⟩
    rw [show i-b*k+1 = i+1-b*k by omega,p.retreat,p.retreat]
    omega
  have := keep _ e
  rw [p.retreat,q.retreat] at this
  omega

/-- Increasing an ordered lift while retaining its value on
right boundaries cannot change the resulting function. -/
theorem edge.enough (pos : 0 < k) (a : Lift k f) (b : Lift k x)
    (more : ∀ i, f i ≤ x i) (keep : ∀ i ∈ edge k f, x i = f i) : x = f := by
  funext j
  apply Int.le_antisymm _ (more j)
  apply Int.le_of_not_gt
  intro bigger
  have stall : f (j+k) = f j := by
    refine interval (P := fun i => f i = f j) rfl ?_ (by omega : j ≤ j+k)
    intro i le ih
    have := a.order i (i+1) (by omega)
    have := b.order _ _ le
    by_cases cut : f i < f (i+1)
    · have := all pos a.turn b.turn keep cut; omega
    omega
  rw [a.turn] at stall
  omega

end Pinwheel.Collective.Synthesis
