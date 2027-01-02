import Pinwheel.Collective.RankInput

/-! Compare the first reply with a collector that receives separate
simultaneous messages. The collector may know the entire query,
the other keys and every label. No sender feedback, variable timing
or uncharged side information about the key is allowed in this
comparison. Only one bit of the tied result is requested. -/
namespace Pinwheel.Collective.Rank.Bound

open Slots

variable {ι : Type} {n k : Nat}

/-- Some participant with a one label is among the best. -/
def Reply (label : ι → Bool) (score : ι → Nat) :=
  ∃ i, label i ∧ ∀ j, score j ≤ score i

/-- Fix one competitor with the other label. Everyone else
has score zero. The two remaining scores decide the answer. -/
def contest (bit : Bool) (self other : Nat) : Prop :=
  if bit then other ≤ self else self ≤ other

theorem two (label : ι → Bool) (score : ι → Nat) (i j : ι)
    (different : label i ≠ label j)
    (quiet : ∀ k, k ≠ i → k ≠ j → score k = 0) :
    Reply label score ↔ contest (label i) (score i) (score j) := by
  unfold Reply contest
  cases bi : label i <;> cases bj : label j <;> simp_all
  all_goals constructor
  · rintro ⟨w, tag, best⟩
    have le := best i
    by_cases e : w = j
    · rwa [e] at le
    have := quiet w (by grind) e
    omega
  · intro le
    refine ⟨j, bj, fun k => ?_⟩
    by_cases e : k = j
    · simp [e]
    by_cases f : k = i
    · rwa [f]
    rw [quiet k f e]; omega
  · rintro ⟨w, tag, best⟩
    have le := best j
    by_cases e : w = i
    · rwa [e] at le
    have := quiet w e (by grind)
    omega
  intro le
  refine ⟨i, bi, fun k => ?_⟩
  by_cases e : k = i
  · simp [e]
  by_cases f : k = j
  · rwa [f]
  rw [quiet k e f]; omega

private theorem alphabet (f : Fin n → Fin (2^k)) (inj : Function.Injective f) :
    n ≤ 2^k := by
  have nd : ((List.finRange n).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (inj eq)) (List.nodup_finRange _)
  have h := nd.length_le_of_subset (l₂ := List.finRange (2^k)) (fun x _ => List.mem_finRange x)
  simpa using h

/-- Even with Q known, take the all-one query. Every overlap in
0 through n is attained by a key with that many ones. Reveal the
competitor's score to the decoder for free. -/
theorem informed (bit : Bool) (send : Fin (n+1) → Fin (2^k))
    (decode : Fin (2^k) → Fin (n+1) → Prop)
    (good : ∀ x y, decode (send x) y ↔ contest bit x.val y.val) :
    n+1 ≤ 2^k := by
  apply alphabet send
  intro x y eq
  have same : ∀ z : Fin (n+1), contest bit x.val z.val ↔ contest bit y.val z.val := by
    intro z; rw [← good, eq, good]
  have a := same x
  have b := same y
  apply Fin.ext
  cases bit <;> simp [contest] at a b <;> omega

def word (x : Fin (2^n)) :=
  (List.finRange n).map (fun i => (BitVec.ofFin x).getLsbD i.val)

def unit (i : Fin n) := (List.finRange n).map (fun j => j == i)

theorem probes (x : Fin (2^n)) (i : Fin n) :
    weight (meet (unit i) (word x)) = ((BitVec.ofFin x).getLsbD i.val).toNat := by
  unfold weight meet word unit
  rw [List.zipWith_map, List.zipWith_self, List.count_eq_countP, List.countP_map]
  simp only [Function.comp_def, BitVec.getLsbD_ofFin]
  cases bit : x.val.testBit i.val
  · rw [Bool.toNat_false, List.countP_eq_zero]
    intro j _
    by_cases e : j = i <;> simp [e, bit]
  rw [List.countP_eq_length_filter]
  apply Nat.le_antisymm
  · apply List.Nodup.length_le_of_subset (l₂ := [i]) ((List.nodup_finRange _).filter _)
    simp [List.subset_def]
  apply List.Nodup.length_le_of_subset (l₁ := [i]) (by simp)
  simp [List.subset_def, bit]

/-- If the key's message is independent of Q, single-position
queries recover every bit. A one-labeled key faces a zero-labeled
key of score one. A zero-labeled key faces a one-labeled key of
score zero. Both rival keys can be fixed before any query. -/
theorem oblivious (bit : Bool) (send : Fin (2^n) → Fin (2^k))
    (decode : Fin (2^k) → Fin n → Prop)
    (good : ∀ x i, decode (send x) i ↔
      contest bit (weight (meet (unit i) (word x))) bit.toNat) : n ≤ k := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply alphabet send
  intro x y eq
  suffices BitVec.ofFin x = BitVec.ofFin y from congrArg BitVec.toFin this
  apply BitVec.eq_of_getLsbD_eq
  intro j bound
  have same := (good x ⟨j, bound⟩).symm
  rw [eq, good, probes, probes] at same
  simp only at same
  cases bit <;> cases a : (BitVec.ofFin x).getLsbD j <;>
    cases b : (BitVec.ofFin y).getLsbD j <;> simp [contest, a, b] at same ⊢

theorem all_scores (i : Fin (n+1)) :
    ∃ key : Mask, key.length = n ∧
      weight (meet (List.replicate n true) key) = i.val := by
  let key := List.replicate i.val true ++ List.replicate (n-i.val) false
  have same : key.length = n := by simp [key]; omega
  refine ⟨key, same, ?_⟩
  have eq : meet (List.replicate n true) key = key := by
    rw [← same]
    generalize key = z
    induction z
    · rfl
    rename_i b xs ih
    simp [meet, List.replicate_succ] at ih ⊢
    exact ih
  rw [eq]
  simp [key, weight, List.count_replicate]

/-- Pick any winner with maximum overlap. Bound the first sample,
including all the query bits, regardless of the number of contenders. -/
theorem first {a t : Nat} {bank : Panel ι a 1} {q : Mask} {key : ι → Mask}
    (start : bank.Input t .overlap q key (fun _ => 0))
    (wire : bank.Wired (t+4*q.length))
    (i : ι) (best : ∀ j, weight (meet q (key j)) ≤ weight (meet q (key i))) :
    ∃ u, u ≤ t+8*q.length+7 ∧ bank.Sunk u 2 ∧
      (bank.Sunk u 1 ↔ Reply (fun j => bank.value j 0)
        (fun j => weight (meet q (key j)))) := by
  let d := bank.cost i
  have all : ∀ j, bank.cost j = q.length - weight (meet q (key j)) := by
    intro j; simp [start.assigned, Metric.cost]
  have min : ∀ j, d ≤ bank.cost j := by
    intro j; unfold d; rw [all, all]; exact Nat.sub_le_sub_left (best j) _
  have early : ∀ s ≤ d, bank.earlier s = 0 := by
    intro s h
    induction s
    · rfl
    rename_i s ih
    have off : bank.occupied s = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      obtain ⟨j, eq⟩ := (bank.valid _).mp on
      have := min j
      omega
    rw [Panel.earlier, off, ih (by omega)]; rfl
  have pr := start.reply (by simpa [Metric.copies] using wire) i 0
  simp only [Metric.copies, Nat.one_mul, ← start.assigned] at pr
  refine ⟨_, ?_, pr.1, pr.2.trans ?_⟩
  · rw [Panel.epoch, early _ (Nat.le_refl _), pulseAt, all]
    simp; omega
  have inside : ∀ j, weight (meet q (key j)) ≤ q.length := by
    intro j
    exact Nat.le_trans List.count_le_length (by simp [meet, start.same j])
  simp only [Reply]
  constructor
  · rintro ⟨k, eq, tag⟩
    refine ⟨k, tag, ?_⟩
    intro j
    rw [all, all] at eq
    have := inside i
    have := inside k
    have := best j
    omega
  rintro ⟨k, tag, top⟩
  refine ⟨k, ?_, tag⟩
  rw [all, all]
  have := best k
  have := top i
  omega

/-- The reporting tail is bounded by the number of possible scores
even when the whole population replies. This bound includes the last
payload and excludes padding, host setup and export. -/
theorem done {a b t : Nat} {bank : Panel ι a b} {q : Mask} {key : ι → Mask}
    (start : bank.Input t .overlap q key (fun _ => 0))
    (wire : bank.Wired (t+4*q.length)) (i : ι) :
    Rest ((bank.engine i).state (t + 4*q.length + (4+pause b)*(q.length+1))) := by
  have previous : ∀ d, bank.earlier d ≤ d := by
    intro d
    induction d
    · exact Nat.le_refl _
    rename_i d ih
    rw [Panel.earlier]
    cases bank.occupied d <;> simp <;> omega
  have answer := Panel.schedule wire (by simpa [Metric.copies] using start.counted i) (q.length+1)
  have le : bank.cost i ≤ q.length := by simp [start.assigned, Metric.cost]
  apply answer.finished wire (bank.bound _ _) (by omega : bank.cost i < q.length+1)
  rw [Panel.epoch, Nat.add_mul, ← Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (previous _)) _

/-- Permit arbitrary encoders and an ideal decoder given Q and a
rival key. Other keys can be held at zero as in `two`. -/
def Correct (n : Nat) (bit : Bool) (send : Mask → Mask → Fin (2^k))
    (decode : Mask → Mask → Fin (2^k) → Prop) :=
  ∀ q x y : Mask, q.length = n → x.length = n → y.length = n →
    (decode q y (send q x) ↔ contest bit (weight (meet q x)) (weight (meet q y)))

theorem knowsQuery {bit : Bool} {send : Mask → Mask → Fin (2^k)}
    {decode : Mask → Mask → Fin (2^k) → Prop} (ok : Correct n bit send decode) :
    n+1 ≤ 2^k := by
  let keys := fun i : Fin (n+1) => Classical.choose (all_scores i)
  have ref : ∀ i, (keys i).length = n ∧
      weight (meet (List.replicate n true) (keys i)) = i.val :=
    fun i => Classical.choose_spec (all_scores i)
  let q := List.replicate n true
  apply informed bit (fun i => send q (keys i)) (fun m j => decode q (keys j) m)
  intro i j
  rw [ok q _ _ (by simp [q]) (ref i).1 (ref j).1]
  unfold q
  rw [(ref i).2, (ref j).2]

private theorem control (bit : Bool) (i : Fin n) :
    weight (meet (unit i) ((List.finRange n).map fun _ => bit)) = bit.toNat := by
  unfold weight meet unit
  rw [List.zipWith_map, List.zipWith_self, List.count_eq_countP, List.countP_map]
  cases bit
  · simp
  rw [List.countP_eq_length_filter]
  apply Nat.le_antisymm
  · apply List.Nodup.length_le_of_subset (l₂ := [i]) ((List.nodup_finRange _).filter _)
    simp [List.subset_def]
  apply List.Nodup.length_le_of_subset (l₁ := [i]) (by simp)
  simp [List.subset_def]

theorem fixedOffer {bit : Bool} {send : Mask → Fin (2^k)}
    {decode : Mask → Mask → Fin (2^k) → Prop}
    (ok : Correct n bit (fun _ => send) decode) : n ≤ k := by
  let rival := (List.finRange n).map (fun _ => bit)
  apply oblivious bit (n := n) (k := k) (fun x => send (word x))
    (fun m i => decode (unit i) rival m)
  intro x i
  have test := ok (unit i) (word x) rival (by simp [unit]) (by simp [word]) (by simp [rival])
  unfold rival at test ⊢
  rw [control] at test
  exact test

end Pinwheel.Collective.Rank.Bound
