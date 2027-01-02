import Pinwheel.Collective.RoundsTree

/-! The same price recurrence counts weakly increasing columns of private offers. -/
namespace Pinwheel.Collective.Rounds

variable {m q n r t i j k v b : Nat}
variable {p u w s : Nat} {x y : Row} {a a' : Offers}

structure Rising (p n : Nat) (x : Row) : Prop where
  small : ∀ i, i < p → x i < n
  up : ∀ i j, i ≤ j → j < p → x i ≤ x j

def Paths (p n t : Nat) := ∃ code : Fin t → Row, (∀ d, Rising p n (code d)) ∧
  ∀ d e, (∀ i, i < p → code d i = code e i) → d = e

def front (x : Row) : Row := fun i => if i = 0 then 0 else x (i-1)
def lift (x : Row) : Row := fun i => x i + 1

theorem Rising.front (h : Rising p (n+1) x) : Rising (p+1) (n+1) (Rounds.front x) := by
  constructor
  · intro i hi
    unfold Rounds.front
    split
    · omega
    exact h.small _ (by omega)
  intro i j ij hj
  unfold Rounds.front
  split <;> split
  · omega
  · omega
  · omega
  exact h.up _ _ (by omega) (by omega)

theorem Rising.lift (h : Rising p n x) : Rising p (n+1) (Rounds.lift x) := by
  exact ⟨fun _ hi => Nat.succ_lt_succ (h.small _ hi),
    fun _ _ ij hj => Nat.succ_le_succ (h.up _ _ ij hj)⟩

theorem Paths.step (tail : Paths p (n+1) u) (higher : Paths (p+1) n w) :
    Paths (p+1) (n+1) (w+u) := by
  obtain ⟨a,ha,ia⟩ := tail
  obtain ⟨b,hb,ib⟩ := higher
  let code : Fin (w+u) → Row := Fin.addCases (fun i => lift (b i)) (fun i => front (a i))
  refine ⟨code,?_,?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [code] <;> first | exact (hb _).lift | exact (ha _).front
  intro i j eq
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [code] at eq
  · exact congrArg _ (ib _ _ (fun l hl => Nat.succ.inj (eq l hl)))
  · have := eq 0 (by omega)
    simp [lift,front] at this
  · have := eq 0 (by omega)
    simp [lift,front] at this
  exact congrArg _ (ia _ _ (fun l hl => by simpa [front] using eq (l+1) (by omega)))

theorem paths_empty (p : Nat) : Paths p 0 (span p 0) := by
  rw [span_zero]
  exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem paths (p n : Nat) : Paths p n (span p n) := by
  induction p generalizing n
  · change Paths 0 n (min n 1)
    refine ⟨fun _ => zero,fun _ => ⟨fun _ h => by omega,fun _ _ _ _ => Nat.le_refl _⟩,?_⟩
    intro i j _
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    omega
  rename_i p ih
  induction n
  · exact paths_empty _
  rename_i n next
  rw [span_succ]
  exact (ih (n+1)).step next

end Pinwheel.Collective.Rounds
