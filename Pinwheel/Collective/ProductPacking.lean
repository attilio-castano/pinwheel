import Pinwheel.Collective.ProductFacts

/-! Specification of the finite set operations and the reserved
observations. Four-bit labels exhaust the Boolean subcube. -/
namespace Pinwheel.Collective.Triangle.Search

variable {op : Product} {p q : Side} {f g : Family} {a b : M} {x y : Nat}

theorem packedBit : (packed f).testBit x ↔ x ∈ f := by
  induction f with
  | nil => simp [packed]
  | cons z zs ih =>
    change (packed zs ||| 1 <<< z).testBit x ↔ _
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero, ih, List.mem_cons]
    grind

theorem readBit : ((x >>> y) &&& 1 == 1) = true ↔ x.testBit y := by
  rw [beq_iff_eq, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq,
    Nat.shiftRight_eq_div_pow, decide_eq_true_eq]

theorem hitsAt (s : g.Perm (labels q)) (m : Mask) :
    y ∈ hits m.toNat g ↔ ∃ b ∈ gl, (m &&& q b).toNat = y := by
  have eq := (s.map (fun x => m.toNat &&& x)).mem_iff (a := y)
  rw [hits, eq, labels]
  simp [List.map_map, Function.comp_def]

theorem reservedAt (l : f.Perm (labels p)) (s : g.Perm (labels q)) :
    (reserved f g).testBit y ↔ ∃ a ∈ gl, ∃ b ∈ gl, (p a &&& q b).toNat = y := by
  rw [reserved, packedBit, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hy⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (l.subset hx)
    exact ⟨a, ha, (hitsAt s _).mp hy⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨_, l.symm.subset (List.mem_map.mpr ⟨a, ha, rfl⟩), (hitsAt s _).mpr hb⟩

theorem commutes (l : f.Perm (labels p)) (s : g.Perm (labels q)) :
    reserved f g = reserved g f := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, reservedAt l s, reservedAt s l]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, x, hx, by rw [BitVec.and_comm]⟩
  · rintro ⟨y, hy, x, hx, rfl⟩
    exact ⟨x, hx, y, hy, by rw [BitVec.and_comm]⟩

theorem Regular.unitHit (r : Regular op) (h : Separates op p q)
    (l : f.Perm (labels p)) (s : g.Perm (labels q)) (u : a ∈ gl) :
    (reserved f g).testBit (p a &&& q b).toNat ↔ b ∈ gl := by
  rw [reservedAt l s]
  constructor
  · rintro ⟨x, hx, y, hy, eq⟩
    apply (r.rank _ u _).mp
    rw [← h (BitVec.toNat_inj.mp eq)]
    exact (r.rank x hx y).mpr hy
  · exact fun hb => ⟨a, u, b, hb, rfl⟩

theorem cubeAt (m : Mask) :
    (cube m.toNat).testBit y ↔ ∃ z ∈ Triangle.cube m, z.toNat = y := by
  rw [cube, packedBit, List.mem_filter, all, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨lt, eq⟩
    refine ⟨BitVec.ofNat 6 y, cubeMem.mpr ?_, ?_⟩
    · apply BitVec.toNat_inj.mp
      simp [Nat.mod_eq_of_lt lt, eq]
    · simp [Nat.mod_eq_of_lt lt]
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.isLt, by rw [← BitVec.toNat_and, cubeMem.mp hz]⟩

theorem Regular.closure (r : Regular op) (h : Separates op p q)
    (l : f.Perm (labels p)) (s : g.Perm (labels q)) : closed f g (reserved f g) := by
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (l.subset hm)
  rw [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  by_cases lit : light (p a).toNat
  · right
    have four := (pool _ (r.heavy h ha)).2 lit
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff, Nat.testBit_and, Bool.and_eq_true, packedBit, hitsAt s, cubeAt]
    constructor
    · rintro ⟨hit, z, hz, rfl⟩
      obtain ⟨b, rfl⟩ := full (r.projects h ha) four hz
      exact ⟨b, (r.unitHit h l s ha).mp hit, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(r.unitHit h l s ha).mpr hb, _, inCube _ q b, rfl⟩
  · exact Or.inl (Bool.eq_false_iff.mpr lit)

theorem Regular.few (r : Regular op) (h : Separates op p q)
    (l : f.Perm (labels p)) (u : b ∈ rankOne) (mem : x ∈ hits (q b).toNat f) :
    (hits (q b).toNat f).count x ≤ 2 := by
  obtain ⟨a, _, rfl⟩ := (hitsAt l _).mp mem
  have perm := l.map (fun z => (q b).toNat &&& z)
  unfold hits
  rw [perm.count_eq, labels, List.count_eq_countP, List.countP_map, List.countP_map]
  apply Nat.le_trans _ (r.small b u (op a b))
  apply List.countP_mono_left
  intro c _ eq
  simp only [Function.comp_apply, beq_iff_eq] at *
  rw [← BitVec.toNat_and, BitVec.toNat_inj, BitVec.and_comm, BitVec.and_comm (q b)] at eq
  exact h eq

theorem Regular.admit (r : Regular op) (h : Separates op p q)
    (l : f.Perm (labels p)) (s : g.Perm (labels q)) (u : b ∈ rankOne) :
    (q b).toNat ∈ all.filter (nonzero f (reserved f g)) := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (q b).isLt, ?_⟩
  simp only [nonzero, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    List.all_eq_true, decide_eq_true_eq, readBit]
  refine ⟨?_, fun x hx => r.few h l u hx⟩
  intro x hx
  obtain ⟨a, ha, rfl⟩ := (hitsAt l _).mp hx
  rw [BitVec.and_comm, r.unitHit h l s ha]
  exact rankNine.2.2 b u

theorem Regular.space (r : Regular op) (h : Separates op p q)
    (l : f.Perm (labels p)) (s : g.Perm (labels q)) : room f (reserved f g) := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (l.subset hx)
  apply decide_eq_true
  have nd := separateNat (r.projects h ha) rankNine.1
  have len : (rankOne.map fun b => (project (p a) q b).toNat).length = 9 := by
    rw [List.length_map, rankNine.2.1]
  rw [← len]
  apply nd.length_le_of_subset
  intro y hy
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, r.admit h l s hb, rfl⟩)

theorem viable (h : Separates mul p q)
    (l : f.Perm (labels p)) (s : g.Perm (labels q)) : fit f g := by
  simp only [fit, Bool.and_eq_true]
  refine ⟨⟨⟨forward.closure h l s, ?_⟩, forward.space h l s⟩, ?_⟩
  · rw [commutes l s]
    exact backward.closure h.swap s l
  · rw [commutes l s]
    exact backward.space h.swap s l

end Pinwheel.Collective.Triangle.Search
