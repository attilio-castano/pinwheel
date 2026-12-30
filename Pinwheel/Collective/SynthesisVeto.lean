import Pinwheel.Collective.SynthesisBoundary

/-! Track paid vetoes on the distinct surviving phases. -/
namespace Pinwheel.Collective.Synthesis

variable {f c w : Map} {k r m i j z : Int} {n t : Nat}

variable {x d : Map} {xs : List Int}

/-- Held positions in the hardware alphabet, or their users. -/
def held (xs : List Int) (x d : Map) :=
  xs.filter (fun i => decide (d (x i) = x i))

def bill (k : Int) (d : Map) := (held (positions k) id d).length

def mark (k : Int) (xs : List Int) (x : Map) := xs.map (fun i => x i%k)

def edit (k : Int) (xs : List Int) (x d : Map) (j : Int) :=
  if j%k ∈ mark k xs x then d j else j+1

theorem held.mem : i ∈ held xs x d ↔ i ∈ xs ∧ d (x i) = x i := by
  simp [held]

theorem held.once (nd : xs.Nodup) : (held xs x d).Nodup := by
  exact nd.filter _

theorem mark.mem : j ∈ mark k xs x ↔ ∃ i ∈ xs, x i%k = j := by
  simp [mark]

theorem mark.once (nd : xs.Nodup) (sep : Separate k xs x) : (mark k xs x).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun hi hj ne eq => ne (sep _ hi _ hj eq)) nd

theorem Period.fixed (p : Period k k d) (j) : d (j%k) = j%k ↔ d j = j := by
  have := p.reduce j
  rw [Int.mul_comm] at this
  have := Int.emod_add_mul_ediv j k
  omega

theorem edit.date (valid : Date k w d) (xs x) : Date k w (edit k xs x d) := by
  constructor
  · intro j; have := valid.move j; unfold edit; split <;> omega
  · intro j h; unfold edit; rw [valid.force j h]; split <;> rfl
  intro j
  unfold edit
  rw [Int.add_emod_right,valid.turn]
  split <;> omega

theorem edit.keep (h : i ∈ xs) (k x d) : edit k xs x d (x i) = d (x i) := by
  exact if_pos (mark.mem.mpr ⟨i,h,rfl⟩)

theorem edit.more (valid : Date k w d) (xs x j) : d j ≤ edit k xs x d j := by
  have := valid.move j
  unfold edit
  split <;> omega

theorem bill.minimum (pos : 0 < k) (valid : Date k w d) (nd : xs.Nodup) (sep : Separate k xs x) :
    (held xs x d).length ≤ bill k d := by
  have live : Separate k (held xs x d) x := fun i hi j hj =>
    sep i (held.mem.mp hi).1 j (held.mem.mp hj).1
  have once := mark.once (held.once nd) live
  rw [bill,← List.length_map (fun i => x i%k)]
  apply once.length_le_of_subset
  intro y hy
  obtain ⟨i,heldHere,rfl⟩ := mark.mem.mp hy
  have fix := (held.mem.mp heldHere).2
  rw [held.mem,positions.mem,id_eq]
  exact ⟨⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ pos⟩, (valid.turn.fixed _).mpr fix⟩

theorem edit.minimal (valid : Date k w d) (xs x) :
    bill k (edit k xs x d) ≤ (held xs x d).length := by
  rw [bill,← List.length_map (fun i => x i%k) (as := held xs x d)]
  apply (held.once (positions.once k)).length_le_of_subset
  intro y hy
  obtain ⟨atPos,fix⟩ := held.mem.mp hy
  obtain ⟨lo,hi⟩ := positions.mem.mp atPos
  simp only [edit,id_eq,Int.emod_eq_of_lt lo hi] at fix
  split at fix
  · rename_i hit
    obtain ⟨i,h,rfl⟩ := mark.mem.mp hit
    exact mark.mem.mpr ⟨i,held.mem.mpr ⟨h,(valid.turn.fixed _).mp fix⟩,rfl⟩
  omega

end Pinwheel.Collective.Synthesis
