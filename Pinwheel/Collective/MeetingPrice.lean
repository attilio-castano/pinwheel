import Pinwheel.Collective.MeetingLayout

/-! An exact space and time trade for fixed bridges. Within one orbit,
a stationary tap can cover at most one new pair per step. -/
namespace Pinwheel.Collective.Meeting

open Crossing
open Classical

variable {m n t f j k i a b h l d r s : Nat}
variable {I : Type}

namespace Layout

variable {g : Layout m n I} {w : List I}

noncomputable def bucket (g : Layout m n I) (w : List I) (c : Fin (m.gcd n)) :=
  w.filter (fun i => decide (Class (g.a i) (g.b i) c))

theorem mem {c i} :
    i ∈ g.bucket w c ↔ i ∈ w ∧ Class (g.a i) (g.b i) c := by
  simp [bucket]

theorem separate (g : Layout m n I) (unique : w.Nodup)
    {cs : List (Fin (m.gcd n))} (ok : cs.Nodup) :
    (cs.flatMap (g.bucket w)).Nodup := by
  induction cs
  · exact List.nodup_nil
  rename_i c cs ih; obtain ⟨out,valid⟩ := List.nodup_cons.mp ok; rw [List.flatMap_cons,List.nodup_append]
  have piece : (g.bucket w c).Nodup := unique.sublist List.filter_sublist
  refine ⟨piece,ih valid,?_⟩; intro i a j b eq; subst j
  obtain ⟨d,inside,hit⟩ := List.mem_flatMap.mp b
  exact out (((mem.mp a).2.unique (mem.mp hit).2).symm ▸ inside)

theorem cost (g : Layout m n I) (unique : w.Nodup)
    (min : ∀ c, r ≤ (g.bucket w c).length) : (m.gcd n)*r ≤ w.length := by
  have lower (cs : List (Fin (m.gcd n))) : cs.length*r ≤ (cs.flatMap (g.bucket w)).length := by
    induction cs
    · simp
    rename_i c cs ih; rw [List.length_cons,List.flatMap_cons,List.length_append,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (min c) ih
  have sub : (List.finRange (m.gcd n)).flatMap (g.bucket w) ⊆ w := by
    intro i h; obtain ⟨c,_,hit⟩ := List.mem_flatMap.mp h; exact (mem.mp hit).1
  simpa using Nat.le_trans (lower _) ((g.separate unique (List.nodup_finRange _)).length_le_of_subset sub)

variable [NeZero m] [NeZero n]

theorem Covers.capacity (full : g.Covers h) (all : ∀ i, i ∈ w)
    (c : Fin (m.gcd n)) : m.lcm n ≤ (g.bucket w c).length*h := by
  let jobs := (List.finRange (m.lcm n)).map (fun z => spot (m := m) (n := n) (c,z))
  have unique : jobs.Nodup := image (List.nodup_finRange _) (fun _ _ _ _ e => congrArg Prod.snd (spot.inj e))
  let sched := grid (g.bucket w c) (List.finRange h)
  have sub : jobs ⊆ sched.map (fun v => g.pair v.2.val v.1) := by
    intro z inside; obtain ⟨x,_,rfl⟩ := List.mem_map.mp inside
    let v : Ticket m n := (c,x)
    obtain ⟨i,j,lt,_,eq⟩ := full (spot v).1 (spot v).2
    have same := spot.classify v
    rw [show spot v = g.pair j i from eq.symm] at same
    have matchClass := (Class.move j (g.a i) (g.b i) c).mp same
    exact List.mem_map.mpr ⟨(i,⟨j,lt⟩),grid.mem.mpr ⟨mem.mpr ⟨all i,matchClass⟩,List.mem_finRange _⟩,eq⟩
  simpa [jobs,sched,grid.length] using unique.length_le_of_subset sub

theorem Covers.lower (full : g.Covers h) (unique : w.Nodup) (all : ∀ i, i ∈ w) :
    m.lcm n ≤ (w.length / (m.gcd n))*h := by
  apply Nat.le_of_not_gt; intro miss
  have min (c) : w.length/(m.gcd n)+1 ≤ (g.bucket w c).length :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le miss (full.capacity all c))
  have pos := Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero (NeZero.ne m))
  exact Nat.not_le_of_lt (Nat.lt_mul_div_succ w.length pos) (g.cost unique min)

def Possible (m n l h : Nat) := ∃ (I : Type) (w : List I) (g : Layout m n I),
  w.Nodup ∧ (∀ i, i ∈ w) ∧ w.length ≤ l ∧ g.Covers h ∧ g.Once h

theorem price : Possible m n l h ↔ m.lcm n ≤ (l / m.gcd n)*h := by
  constructor
  · rintro ⟨I,w,g,unique,all,le,full,_⟩
    exact Nat.le_trans (full.lower unique all) (Nat.mul_le_mul_right _ (Nat.div_le_div_right le))
  intro fit; let k := l / m.gcd n
  have per := Nat.lcm_pos (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.pos_of_ne_zero (NeZero.ne n))
  have pos := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le per fit)
  refine ⟨Index m n k,grid (List.finRange _) (List.finRange _),blocks m n k h,
    grid.unique (List.nodup_finRange _) (List.nodup_finRange _),?_,?_,blocks.cover pos fit,blocks.once _ _⟩
  · exact fun ⟨_,_⟩ => grid.mem.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
  rw [grid.length,List.length_finRange,List.length_finRange]; exact Nat.mul_div_le _ _

omit [NeZero m] [NeZero n] in
theorem panel : Possible 15 16 60 4 ∧ ¬Possible 15 16 60 3 ∧
    ¬Possible 15 16 59 4 ∧ Possible 4 6 2 12 ∧ ∀ h, ¬Possible 4 6 1 h := by
  simp only [price]; simp +decide

end Layout

end Pinwheel.Collective.Meeting
