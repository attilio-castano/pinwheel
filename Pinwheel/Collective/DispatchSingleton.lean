import Pinwheel.Collective.DispatchDialogue

/-! Charge a private choice of vehicle. The diagonal queries compare a complete
word of scores, with the direction reversed at the final job. -/
namespace Pinwheel.Collective.Dispatch

variable {n s j k t m b L : Nat} {v : Fin n} {x y : Matrix n s} {a : Pool n}
  {r : Price s} {d : Plan s} {u w : Word} {f : Test}

open Conversation (Tree)

abbrev Row (k s : Nat) := Fin (k+1) → Fin (2^s)
abbrev Token (k s : Nat) := Fin (2^(s*(k+1)))

def profile (k s : Nat) : Codes (Row k s) (2^(s*(k+1))) :=
  parallel (k+1) (identity (2^s))

def maximum (s : Nat) : Fin (2^s) := ⟨2^s-1,by have := Nat.two_pow_pos s; omega⟩

def worst (k s : Nat) : Row k s :=
  fun j => if j.val = k then ⟨0,Nat.two_pow_pos s⟩ else maximum s

/-- This is the only reservation plan accepting the extreme profile in this family. -/
def facing (p : Row k s) : Nat → Price s :=
  fun j => if e : j < k then (p ⟨j,by omega⟩).succ else (p (Fin.last k)).castSucc

def testsAt (p : Row k s) : Plan s := fun j => some (facing p j)

variable {p q : Row k s}

theorem reached (r' : Nat → Price s) :
    before x (sole v) (fun j => some (r' j)) k v = true ↔
    ∀ j < k, (x v j).val < (r' j).val := by
  induction k
  · simp [before,sole]
  rename_i k ih
  rw [removed (r:=r' k) rfl,Bool.and_eq_true,ih]
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_le]
  constructor
  · rintro ⟨q,l⟩ j h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|p
    · exact l
    · exact q j p
  · intro h
    exact ⟨fun j p => h j (by omega),h k (by omega)⟩

def dominates (p q : Row k s) :=
  (∀ j : Fin (k+1), j.val < k → (p j).val ≤ (q j).val) ∧
    (q (Fin.last k)).val ≤ (p (Fin.last k)).val

theorem diagonal : staffed x (sole v) (testsAt q) k = true ↔ dominates (crop (k+1) x v) q := by
  unfold testsAt
  rw [active (r:=facing q k) rfl,Bool.and_eq_true,decide_eq_true_eq,reached]
  refine and_congr ?_ (by simp [facing,crop])
  constructor
  · intro h j e
    simpa [facing,e,crop,Nat.lt_succ_iff] using h j e
  · intro h j e
    simpa [facing,e,crop,Nat.lt_succ_iff] using h ⟨j,by omega⟩ e

theorem dominates.same : dominates p p := by
  exact ⟨fun _ _ => Nat.le_refl _,Nat.le_refl _⟩

theorem dominates.unique (l : dominates p q) (r : dominates q p) : p = q := by
  funext i
  apply Fin.ext
  by_cases h : i.val < k
  · exact Nat.le_antisymm (l.1 i h) (r.1 i h)
  have z : i = Fin.last k := Fin.ext (by simp; omega)
  rw [z]
  exact Nat.le_antisymm r.2 l.2

theorem dominates.extreme : dominates p (worst k s) := by
  constructor
  · intro i h
    simp [worst,Nat.ne_of_lt h,maximum]
    exact Nat.le_pred_of_lt (p i).isLt
  · simp [worst]

abbrev Key (n k s : Nat) := Fin n × Token k s

def unusual (k s : Nat) := (profile k s).put (worst k s)

def roster (n k s : Nat) :=
  (List.finRange n).flatMap fun v =>
    ((List.finRange (2^(s*(k+1)))).erase (unusual k s)).map (Prod.mk v)

def panel (v : Fin n) (k s : Nat) := (v,unusual k s) :: roster n k s

def scores (e : Key n k s) : Matrix n s :=
  pad (fun i => if i = e.1 then (profile k s).get e.2 else worst k s)

def ask (e : Key n k s) := (e.1, facing ((profile k s).get e.2))

variable {i j' : Key n k s}

theorem ordinary_key (m : i ∈ roster n k s) : i.2 ≠ unusual k s := by
  obtain ⟨a,_,u⟩ := List.mem_flatMap.mp m
  obtain ⟨r,y,rfl⟩ := List.mem_map.mp u
  intro e
  exact (List.nodup_finRange _).not_mem_erase (a:=unusual k s) (e ▸ y)

theorem names : (panel v k s).Nodup := by
  rw [panel,List.nodup_cons]
  refine ⟨fun m => ordinary_key m rfl,?_⟩
  rw [roster,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ ((List.nodup_finRange _).erase _)
    exact fun {_ _} e h => e (congrArg Prod.snd h)
  · refine List.Pairwise.imp ?_ (List.nodup_finRange _)
    intro a b h u au w bw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp au
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp bw
    exact fun e => h (congrArg Prod.fst e)

theorem panel_size : (panel v k s).length = n * (2^(s*(k+1))-1) + 1 := by
  simp [panel,roster,List.length_flatMap,List.length_erase_of_mem (List.mem_finRange _),
    List.map_const',List.sum_replicate_nat]

theorem view (i : Key n k s) (v : Fin n) : crop (k+1) (scores i) v =
    if v = i.1 then (profile k s).get i.2 else worst k s := by
  funext j
  simp [crop,scores,pad]

theorem rejects (m : i ∈ panel v k s) (h : i.1 ≠ j'.1)
    (q : staffed (scores j') (sole i.1) (fun t => some ((ask i).2 t)) k = true) : i.1 = v := by
  have a := diagonal (q:=(profile k s).get i.2) |>.mp q
  rw [view,if_neg h] at a
  have e := a.unique dominates.extreme
  rcases List.mem_cons.mp m with rfl|p
  · rfl
  exfalso
  apply ordinary_key p
  exact ((profile k s).put_get _).symm.trans (congrArg (profile k s).put e.symm)

abbrev Request (n s : Nat) := Fin n × (Nat → Price s)
abbrev Protocol (n s : Nat) := Tree (Request n s) (Matrix n s)

def Exact (T : Protocol n s) (k : Nat) :=
  ∀ x a, T.read x a = staffed x (sole a.1) (fun t => some (a.2 t)) k

variable {T : Protocol n s} {d₀ : Nat}

theorem collision (m : i ∈ panel v k s) (m' : j' ∈ panel v k s) (eq : Exact T k)
    (l : T.read (scores i) (ask j') = true) (r : T.read (scores j') (ask i) = true) :
    i = j' := by
  rw [eq] at l r
  have e : i.1 = j'.1 := by
    apply Classical.byContradiction
    intro h
    exact h ((rejects m h r).trans (rejects m' (Ne.symm h) l).symm)
  have p := (diagonal (q:=(profile k s).get j'.2)).mp l
  have q := (diagonal (q:=(profile k s).get i.2)).mp r
  simp only [ask] at p q
  rw [view,if_pos e.symm] at p
  rw [view,if_pos e] at q
  apply Prod.ext e
  rw [←(profile k s).put_get i.2, p.unique q,(profile k s).put_get]

theorem singleton_cost (v : Fin n) (eq : Exact T k) :
    n * (2^(s*(k+1))-1) + 1 ≤ T.basis.length := by
  rw [←panel_size (v:=v)]
  apply diagonals (b:=true) (a:=ask) (c:=scores) names
  · intro i _
    rw [eq]
    apply (diagonal (q:=(profile k s).get i.2)).mpr
    simp only [view,ask,if_true]
    exact dominates.same
  · exact fun _ m _ m' => collision m m' eq

theorem feedback (v : Fin n) (eq : Exact T k) (w : Adaptive d₀ T) :
    n * (2^(s*(k+1))-1) + 1 ≤ 3^d₀ := by
  exact Nat.le_trans (singleton_cost v eq) w.leaves

theorem power_limit (a b d : Nat) (m : 0 < b) (p : 2^a * (2^b-1)+1 ≤ 2^d) :
    a+b ≤ d := by
  cases b
  · omega
  rename_i k
  have t : 2^k ≤ 2^(k+1)-1 := by
    have z := Nat.two_pow_pos k
    rw [Nat.pow_succ]
    omega
  have u := Nat.mul_le_mul_left (2^a) t
  rw [←Nat.pow_add] at u
  have y : 2^(a+k) < 2^d := by omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp y

theorem serial {a : Nat} {T : Protocol (2^a) s} (pos : 0 < s) (eq : Exact T k) :
    a+s*(k+1) ≤ T.depth := by
  apply power_limit _ _ _ (Nat.mul_pos pos (Nat.succ_pos k))
  exact Nat.le_trans (singleton_cost ⟨0,Nat.two_pow_pos a⟩ eq) T.size

end Pinwheel.Collective.Dispatch
