import Pinwheel.Collective.TriangleProtocol

/-! Seven positions suffice for parity. Exact recovery needs
eight even when the decoder is an arbitrary function of duration.
We start by filling the seven-position decoder's entire range. -/
namespace Pinwheel.Collective.Triangle

variable {k n : Nat} {e f g : Encoder 7} {d : Nat → Nat}
theorem exactWorks : Computes left middle right (excess 8) triangles := by
  intro x y z
  simp [excess, stop, (check x y z).2.1]

theorem parityWorks :
    Computes (cycle 0) (cycle 1) (cycle 2) (fun t => odd (excess 7 t)) tri := by
  intro x y z
  simpa [excess, stop] using (check x y z).2.2.1

theorem bound (x y z : M) : stop (cycle 0 x) (cycle 1 y) (cycle 2 z) ≤ 378 := by
  have hi := (check x y z).2.2.2
  unfold stop
  omega

theorem examples : stop (cycle 0 7) (cycle 1 7) (cycle 2 7) = 378 ∧
    stop (left 15) (middle 15) (right 15) = 385 := by
  decide +kernel

private theorem card {f : Fin k → Fin n}
    (inj : ∀ ⦃i j⦄, f i = f j → i = j) :
    (List.map f (List.finRange k)).Nodup := by
  exact List.Pairwise.map f (fun _ _ ne eq => ne (inj eq)) (List.nodup_finRange _)

private theorem surject {f : Fin k → Fin k}
    (inj : ∀ ⦃i j⦄, f i = f j → i = j) (x : Fin k) :
    ∃ i, f i = x := by
  apply Classical.byContradiction
  intro no
  have fresh : x ∉ (List.finRange k).map f := by simpa using no
  have nd := List.nodup_cons.mpr ⟨fresh, card inj⟩
  have lim := nd.length_le_of_subset (l₂ := List.finRange k) (fun _ _ => List.mem_finRange _)
  simp at lim
  omega

def atBit (x : BitVec k) (i : Fin k) := x.getLsbD i.val

theorem population (x : BitVec k) : pop x = (List.finRange k).countP (atBit x) := by
  have map : List.ofFn (atBit x) = (List.finRange k).map (atBit x) := by
    simp [List.finRange, List.map_ofFn, Function.comp_def]
  change (List.ofFn (atBit x)).countP id = _
  rw [map, List.countP_map]
  rfl

theorem popBound (x : BitVec k) : pop x ≤ k := by
  rw [population]
  simpa using (List.countP_le_length (p := atBit x) (l := List.finRange k))

theorem popMono (x y : BitVec k) : pop (x &&& y) ≤ pop x := by
  rw [population, population]
  apply List.countP_mono_left
  simp [atBit]; grind

theorem holds {x y : BitVec k} (eq : pop (x &&& y) = pop x) (i : Fin k) :
    atBit x i → atBit y i := by
  rw [BitVec.and_comm, population, population] at eq
  have cover : ((List.finRange k).filter (atBit x)).countP (atBit y) =
      ((List.finRange k).filter (atBit x)).length := by
    rw [List.countP_filter, ← List.countP_eq_length_filter]
    have both : atBit (y &&& x) = fun i => atBit y i && atBit x i := by funext i; simp [atBit]
    exact both ▸ eq
  intro yes
  exact List.countP_eq_length.mp cover i (List.mem_filter.mpr ⟨List.mem_finRange _, yes⟩)

theorem saturated {x : BitVec k} (hi : pop x = k) :
    ∀ i, atBit x i := by
  rw [population] at hi
  exact fun i => List.countP_eq_length.mp (hi.trans List.length_finRange.symm) i (List.mem_finRange _)

def sample (j : Fin 8) : M × M × M :=
  ([(0,0,0),(1,1,1),(1,3,5),(3,7,5),(3,15,5),(7,7,15),(7,15,15),(15,15,15)])[j.val]'(by
    simp)
def val (j : Fin 8) := triangles (sample j).1 (sample j).2.1 (sample j).2.2

def Exact (e f g : Encoder 7) (d : Nat → Nat) :=
  ∀ x y z, d (joint (e x) (f y) (g z)) = triangles x y z

def raw (e f g : Encoder 7) (j : Fin 8) : Fin 8 :=
  ⟨joint (e (sample j).1) (f (sample j).2.1) (g (sample j).2.2), Nat.lt_succ_of_le (popBound _)⟩

private theorem different : ∀ i j, val i = val j → i = j := by
  decide +kernel

theorem Exact.covers (h : Exact e f g d) (j : Fin 8) : ∃ i, raw e f g i = j := by
  apply surject
  intro i k eq
  apply different
  have obs (i : Fin 8) : d (raw e f g i).val = val i := h _ _ _
  rw [← obs, ← obs, eq]

theorem Exact.reflect (h : Exact e f g d) {x y : BitVec 7} (eq : d (pop x) = d (pop y)) :
    pop x = pop y := by
  obtain ⟨i, left⟩ := h.covers ⟨pop x, Nat.lt_succ_of_le (popBound _)⟩
  obtain ⟨j, right⟩ := h.covers ⟨pop y, Nat.lt_succ_of_le (popBound _)⟩
  have l : (raw e f g i).val = pop x := congrArg Fin.val left
  have r : (raw e f g j).val = pop y := congrArg Fin.val right
  have obs (i : Fin 8) : d (raw e f g i).val = val i := h _ _ _
  have same := different i j (by rw [← obs, ← obs, l, r, eq])
  rw [← l, ← r, same]

theorem Exact.filled (h : Exact e f g d) (k : Fin 8) :
    ∃ x y z, joint (e x) (f y) (g z) = k.val := by
  obtain ⟨i, hi⟩ := h.covers k
  exact ⟨(sample i).1, (sample i).2.1, (sample i).2.2, congrArg Fin.val hi⟩

theorem intersectionBit (x y z : BitVec k) (i : Fin k) :
    atBit (x &&& y &&& z) i ↔ atBit x i ∧ atBit y i ∧ atBit z i := by
  simp [atBit, and_assoc]

theorem noBit {x : BitVec k} (zero : pop x = 0) (i : Fin k) : ¬atBit x i := by
  rw [population] at zero
  exact List.countP_eq_zero.mp zero _ (List.mem_finRange _)

theorem allThree {x y z : BitVec k} (hi : joint x y z = k) :
    ∀ i, atBit x i ∧ atBit y i ∧ atBit z i := by
  exact fun i => (intersectionBit _ _ _ _).mp (saturated hi i)

theorem free {x y z : BitVec k} (ok : ∀ i, atBit y i ∧ atBit z i) :
    x &&& y &&& z = x := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have eq := ok ⟨j,hj⟩
  simp [atBit] at eq
  simp [hj] at eq
  simp [eq]

theorem unchanged {x y z : BitVec k} (eq : joint x y z = pop x)
    (i : Fin k) (hit : atBit x i) : atBit y i ∧ atBit z i := by
  unfold joint at eq
  rw [BitVec.and_assoc] at eq
  have both := holds eq i hit
  simpa [atBit] using both

theorem emptyLeft : ∀ x y, triangles 0 x y = 0 ∧ triangles x 0 y = 0 := by
  decide +kernel

/-- If the zero row used a slot, that slot would have to occur in
every triple. But the decoder also has to use the count zero. -/
theorem Exact.atZero (h : Exact e f g d) : d 0 = 0 := by
  obtain ⟨p, q, r, hi⟩ := h.filled 7
  have all := allThree hi
  have l : d (pop (e 0)) = 0 := by
    have eq := h 0 q r
    rw [joint, free (fun i => (all i).2), (emptyLeft q r).1] at eq
    exact eq
  have mid : d (pop (f 0)) = 0 := by
    have eq := h p 0 r
    rw [joint, BitVec.and_comm (e p), free (fun i => ⟨(all i).1, (all i).2.2⟩),
      (emptyLeft p r).2] at eq
    exact eq
  have lower (y z : M) : joint (e 0) (f y) (g z) = pop (e 0) :=
    h.reflect (((h 0 y z).trans (emptyLeft y z).1).trans l.symm)
  have upper (x z : M) : joint (f 0) (e x) (g z) = pop (f 0) := by
    rw [joint, BitVec.and_comm (f 0)]
    exact h.reflect (((h x 0 z).trans (emptyLeft x z).2).trans mid.symm)
  obtain ⟨x, y, z, eq⟩ := h.filled 0
  suffices pop (e 0) = 0 by simpa only [this] using l
  rw [population, List.countP_eq_zero]
  intro i _ lit
  have hit := (unchanged (lower 0 z) i lit).1
  have other := (unchanged (upper x z) i hit).1
  exact noBit eq i ((intersectionBit _ _ _ _).mpr ⟨other, unchanged (lower y z) i lit⟩)

def arcA (i : Fin 8) := 1#4 <<< (i.val/2)
def arcB (i : Fin 8) := 1#4 <<< (i.val%4)
def arcC (i : Fin 8) := 1#4 <<< (2*(i.val%2)+i.val/4)

private theorem literal : ∀ i, triangles (arcA i) (arcB i) (arcC i) = 1 := by
  decide +kernel

private theorem crossed : ∀ i j,
    triangles (arcA j) (arcB i) (arcC i) ≠ 0 →
    triangles (arcA i) (arcB j) (arcC i) ≠ 0 → i = j := by
  decide +kernel

private theorem Exact.positive (h : Exact e f g d) (i : Fin 8) :
    ∃ j, atBit (e (arcA i)) j ∧ atBit (f (arcB i)) j ∧ atBit (g (arcC i)) j := by
  have pos : 0 < joint (e (arcA i)) (f (arcB i)) (g (arcC i)) := by
    apply Nat.pos_of_ne_zero
    intro eq
    have bad := h (arcA i) (arcB i) (arcC i)
    rw [eq, h.atZero, literal] at bad
    contradiction
  rw [joint, population] at pos
  obtain ⟨j, _, hit⟩ := List.countP_pos_iff.mp pos
  exact ⟨j, (intersectionBit _ _ _ _).mp hit⟩

private theorem Exact.sees (h : Exact e f g d) {x y z : M} {j : Fin 7}
    (a : atBit (e x) j) (b : atBit (f y) j) (c : atBit (g z) j) :
    triangles x y z ≠ 0 := by
  intro empty
  have eq : joint (e x) (f y) (g z) = 0 :=
    h.reflect (y := 0#7) (((h x y z).trans empty).trans h.atZero.symm)
  exact noBit eq j ((intersectionBit _ _ _ _).mpr ⟨a,b,c⟩)

theorem Exact.impossible (h : Exact e f g d) : False := by
  let index (i : Fin 8) := Classical.choose (h.positive i)
  have hit (i : Fin 8) : atBit (e (arcA i)) (index i) ∧ atBit (f (arcB i)) (index i) ∧
      atBit (g (arcC i)) (index i) := Classical.choose_spec (h.positive i)
  have inj : ∀ ⦃i j⦄, index i = index j → i = j := by
    intro i j eq
    have other := hit j
    rw [← eq] at other
    exact crossed i j (h.sees other.1 (hit i).2.1 (hit i).2.2)
      (h.sees (hit i).1 other.2.1 (hit i).2.2)
  have bad := (card inj).length_le_of_subset (l₂ := List.finRange 7) (fun _ _ => List.mem_finRange _)
  simp at bad

theorem exactMinimum {e f g : Encoder k} {d : Nat → Nat}
    (works : Computes e f g d triangles) : 8 ≤ k := by
  apply Classical.byContradiction
  intro no
  have le : k ≤ 7 := by omega
  apply Exact.impossible (e := fun x => (e x).setWidth 7) (f := fun x => (f x).setWidth 7)
    (g := fun x => (g x).setWidth 7) (d := fun n => d (337+5*k+n))
  intro x y z
  rw [widenJoint _ _ _ le]
  exact works x y z

end Pinwheel.Collective.Triangle
