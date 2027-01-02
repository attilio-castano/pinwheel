import Pinwheel.Collective.RetryLaps

/-! A program which permutes the represented phases has a simple
first block. A run of passes must leave the hole in exactly the
right place before a miss or at termination. -/
namespace Pinwheel.Collective.Retry

open Cycle (on off)

structure Returns (k : Nat) (w : List Bool) : Prop where
  inside : ∀ q, q < k → run k q w < k
  distinct : ∀ i j, i < k → j < k → run k i w = run k j w → i = j

variable {k q i j n : Nat} {u v w : List Bool}

theorem Returns.perm (a : Returns k u) :
    ((List.range k).map fun q => run k q u).Perm (List.range k) := by
  let xs := (List.range k).map fun q => run k q u
  have nd : xs.Nodup := List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun x y ne eq => ne (a.distinct _ _ (List.mem_range.mp x) (List.mem_range.mp y) eq))
    List.nodup_range)
  have sub : xs ⊆ List.range k := by
    intro q m
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (a.inside _ (List.mem_range.mp h))
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro q
  refine ⟨fun h => sub h, fun m => ?_⟩
  apply Classical.byContradiction
  intro absent
  have more : (q::xs).Nodup := List.nodup_cons.mpr ⟨absent,nd⟩
  have bound := more.length_le_of_subset (l₂ := List.range k) (by
    intro i h
    rcases List.mem_cons.mp h with rfl | t
    · exact m
    exact sub t)
  simp [xs] at bound
  omega

theorem Returns.onto (a : Returns k u) (lt : q < k) :
    ∃ i, i < k ∧ run k i u = q := by
  simpa only [List.mem_range,List.mem_map] using a.perm.mem_iff.mpr (List.mem_range.mpr lt)

theorem Returns.tail (a : Returns k u) (all : Returns k (u++v)) : Returns k v := by
  constructor
  · intro q lt
    obtain ⟨i,x,rfl⟩ := a.onto lt
    rw [← join]
    exact all.inside _ x
  intro i j x y h
  obtain ⟨l,le,rfl⟩ := a.onto x
  obtain ⟨r,lt,rfl⟩ := a.onto y
  rw [← join,← join] at h
  exact congrArg (fun q => run k q u) (all.distinct _ _ le lt h)

theorem Returns.seq (a : Returns k u) (b : Returns k v) : Returns k (u++v) := by
  constructor
  · intro q lt
    rw [join]
    exact b.inside _ (a.inside _ lt)
  intro i j x y eq
  rw [join,join] at eq
  exact a.distinct _ _ x y (b.distinct _ _ (a.inside _ x) (a.inside _ y) eq)

variable (hk : 3 ≤ k)

include hk

theorem lap_returns : Returns k (on (k+1)) := by
  constructor
  · intro i le
    rwa [(pass_lap hk (Nat.le_of_lt le)).1]
  intro i j x y eq
  rwa [(pass_lap hk (Nat.le_of_lt x)).1,(pass_lap hk (Nat.le_of_lt y)).1] at eq

theorem rotates : Returns k [false] := by
  constructor
  · intro i lt
    simp [run,move]
    grind
  intro i j x y eq
  simp [run,move] at eq
  grind

theorem repeat_R (k' : Nat) : Returns k (off k') := by
  induction k'
  · exact ⟨fun _ lt => lt,fun _ _ _ _ eq => eq⟩
  rename_i n ih
  rw [off,List.replicate_succ]
  exact (rotates hk).seq ih

theorem swap_returns : Returns k (cell .swap) := by
  have base := repeat_R hk 3
  constructor
  · intro q lt
    rw [(short hk lt .swap).1]
    have := base.inside _ lt
    simp only [effect]
    grind
  intro i j x y same
  rw [(short hk x .swap).1,(short hk y .swap).1] at same
  exact base.distinct _ _ x y ((Transform.inverse (1 : Nat) 2).injective same)

theorem interrupted (pos : 0 < n) (lt : n ≤ k)
    (ok : Returns k (on n ++ false::w)) : n = 2 := by
  have first : run k (k-n) (on n) = k := by
    have := pass_run (n := n) (q := k-n) hk (by omega) (by omega)
    omega
  by_cases eq : n = 2
  · exact eq
  let i := if n = 1 then 0 else k+2-n
  have small : i < k := by unfold i; split <;> omega
  have second : run k i (on n) = 1 := by
    have alt : i+n = 1 ∨ i+n = k+2 := by unfold i; split <;> omega
    have := pass_run (n := n) hk (Nat.le_of_lt small) (by omega)
    omega
  have same : move k k false = move k 1 false := by simp [move]; grind
  have bad := ok.distinct (k-n) i (by omega) small (by
    rw [join,join,first,second]
    exact congrArg (fun q => run k q w) same)
  unfold i at bad
  split at bad <;> omega

omit hk in
private theorem first_passes (w : List Bool) :
    ∃ n v, w = on n ++ v ∧ (v = [] ∨ ∃ x, v = false::x) := by
  induction w
  · exact ⟨0,[],rfl,Or.inl rfl⟩
  rename_i b w ih
  cases b
  · exact ⟨0,false::w,rfl,Or.inr ⟨w,rfl⟩⟩
  obtain ⟨n,v,rfl,tail⟩ := ih
  exact ⟨n+1,v,by simp [on,List.replicate_succ],tail⟩

theorem Returns.first (a : Returns k w) :
    w = [] ∨ ∃ v, Returns k v ∧
      (w = false::v ∨ w = cell .swap ++ v ∨ w = on (k+1) ++ v) := by
  obtain ⟨n,v,rfl,tail⟩ := first_passes w
  by_cases many : k+1 ≤ n
  · obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le many
    have sep : on n = on (k+1) ++ on m := by rw [on,on,on,List.replicate_append_replicate,eq]
    rw [sep,List.append_assoc] at a ⊢
    exact Or.inr ⟨_,(lap_returns hk).tail a,Or.inr (Or.inr rfl)⟩
  rcases tail with rfl | ⟨x,rfl⟩
  · rw [List.append_nil] at a ⊢
    by_cases zero : n = 0
    · exact Or.inl (by simp [zero,on])
    have := a.inside (k-n) (by omega)
    have := pass_run (n := n) (q := k-n) hk (by omega) (by omega)
    omega
  by_cases zero : n = 0
  · subst n
    exact Or.inr ⟨x,(rotates hk).tail a,Or.inl rfl⟩
  obtain rfl := interrupted hk (by omega) (by omega) a
  exact Or.inr ⟨x,(swap_returns hk).tail a,Or.inr (Or.inl rfl)⟩

end Pinwheel.Collective.Retry
