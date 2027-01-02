import Pinwheel.Collective.DispatchMaximum

/-! On a vacancy test, a newly invited worker is always available at the last job.
Within one invitation, each early job has just one possible winner. -/
namespace Pinwheel.Collective.Dispatch

variable {n s j k t : Nat} {i v : Fin n} {a : Pool n} {h : 0 < s}
  {x y : Matrix n s} {d : Plan s} {r : Price s}

structure Fleet (n k : Nat) where
  invite : Pool n
  owner : Fin (k+1) → Fin n
  different : Function.Injective owner
  here : ∀ t, invite (owner t) = true

abbrev Scale (k s : Nat) := Fin (k+1) → Fin (2^s-1)

def early (S : Fleet n k) (i : Fin n) :=
  (List.finRange k).any (fun u => S.owner u.castSucc == i)

def plusOne (u : Fin (2^s-1)) : Fin (2^s) := ⟨u.val+1,by omega⟩

def trial (S : Fleet n k) (p : Scale k s) : Matrix n s := fun i j =>
  if e : j < k then
    if S.owner ⟨j,by omega⟩ = i then plusOne (p ⟨j,by omega⟩) else ⟨0,Nat.two_pow_pos s⟩
  else if !S.invite i || early S i then maximum s
  else ⟨(p (Fin.last k)).val,by have := (p (Fin.last k)).isLt; omega⟩

def price (q : Scale k s) (j : Nat) :=
  (plusOne (q (if e : j < k then ⟨j,by omega⟩ else Fin.last k))).castSucc

def plan (q : Scale k s) : Plan s := fun j => some (price q j)

variable {S T : Fleet n k} {p q : Scale k s} {z : Fin k}

theorem in_price : 0 < (price q j).val ∧ (price q j).val ≤ (maximum s).val := by
  simp only [price,plusOne,Fin.val_castSucc,maximum]
  generalize q _ = u
  omega

theorem exclusive (e : j < k)
    (m : takes (trial S p) j a (plan q j) i = true) :
    S.owner ⟨j,by omega⟩ = i := by
  have v := (takes_iff.mp m).1.2
  by_cases y : S.owner ⟨j,by omega⟩ = i
  · exact y
  simp [trial,e,y] at v
  have t := (in_price (q:=q) (j:=j)).1
  simp [v] at t

theorem kept (m : ∀ j : Fin (k+1), j.val < t → S.owner j ≠ i) (lt : t ≤ k)
    (yes : a i = true) : before (trial S p) a (plan q) t i = true := by
  apply persists.mpr
  refine ⟨yes,?_⟩
  intro j b h
  exact m ⟨j,by omega⟩ b (exclusive (by omega) h)

theorem outsider (yes : T.invite i = true) (no : S.invite i = false) :
    staffed (trial S p) T.invite (plan q) k = true := by
  apply (staffing (r:=price q k) rfl).mpr
  refine ⟨i,kept ?_ (Nat.le_refl _) yes,?_⟩
  · intro j _ e
    rw [←e,S.here] at no
    contradiction
  · simpa [trial,no] using (in_price (q:=q) (j:=k)).2

theorem waiting (j : Fin (k+1)) :
    before (trial S p) S.invite (plan q) j.val (S.owner j) = true := by
  refine kept ?_ (by omega) (S.here _)
  intro i h e
  exact (Nat.ne_of_lt h) (congrArg Fin.val (S.different e))

theorem salary :
    (price q z).val ≤ (trial S p (S.owner z.castSucc) z).val ↔
      (q z.castSucc).val ≤ (p z.castSucc).val := by
  simp only [price,trial,plusOne,z.isLt,dif_pos,Fin.val_castSucc]
  rw [if_pos (show S.owner ⟨z.val,by omega⟩ = S.owner z.castSucc by rfl)]
  exact Nat.succ_le_succ_iff

theorem employed :
    takes (trial S p) z (before (trial S p) S.invite (plan q) z) (plan q z) (S.owner z.castSucc) =
      true ↔ (q z.castSucc).val ≤ (p z.castSucc).val := by
  constructor
  · intro p
    exact salary.mp (takes_iff.mp p).1.2
  · intro e
    have a : feasible (trial S p) z (before (trial S p) S.invite (plan q) z)
        (price q z) (S.owner z.castSucc) := ⟨waiting z.castSucc,salary.mpr e⟩
    obtain ⟨i,h⟩ := admitted a
    rw [show S.owner z.castSucc = i from exclusive (q:=q) z.isLt h]
    exact h

theorem spare :
    before (trial S p) S.invite (plan q) k (S.owner z.castSucc) = true ↔
      (p z.castSucc).val < (q z.castSucc).val := by
  rw [persists]
  constructor
  · intro e
    exact Nat.lt_of_not_ge (fun h => e.2 z z.isLt (employed.mpr h))
  · intro h
    refine ⟨S.here _,?_⟩
    intro j b m
    have u := S.different (exclusive b m)
    have w : j = z.val := congrArg Fin.val u
    subst j
    exact Nat.not_le_of_gt h (employed.mp m)

def covers (p q : Scale k s) :=
  (∀ z : Fin k, (q z.castSucc).val ≤ (p z.castSucc).val) ∧
    (p (Fin.last k)).val ≤ (q (Fin.last k)).val

theorem survived (e : early S i = true) :
    (price q k).val ≤ (trial S p i k).val := by
  simpa [trial,e] using (in_price (q:=q) (j:=k)).2

theorem cheap (yes : S.invite i = true) (e : early S i = false) :
    (price q k).val ≤ (trial S p i k).val ↔
    (q (Fin.last k)).val < (p (Fin.last k)).val := by
  simp [trial,price,yes,e,plusOne]
  exact Iff.rfl

theorem idle : early S (S.owner (Fin.last k)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨t,_,b⟩ := List.any_eq_true.mp h
  have q : t.val = k := congrArg Fin.val (S.different (of_decide_eq_true (by simpa using b)))
  omega

theorem vacant : staffed (trial S p) S.invite (plan q) k = false ↔ covers p q := by
  rw [←Bool.not_eq_true,staffing (r:=price q k) rfl]
  constructor
  · intro no
    constructor
    · intro z
      apply Nat.le_of_not_lt
      intro h
      have e : early S (S.owner z.castSucc) = true :=
        List.any_eq_true.mpr ⟨z,List.mem_finRange _,by simp⟩
      exact no ⟨_,spare.mpr h,survived e⟩
    · apply Nat.le_of_not_lt
      intro h
      exact no ⟨_,waiting (Fin.last k),(cheap (S.here _) idle).mpr h⟩
  · rintro ⟨all,last⟩ ⟨i,m,e⟩
    cases b : early S i
    · exact Nat.not_lt_of_ge last ((cheap (persists.mp m).1 b).mp e)
    · obtain ⟨t,_,h⟩ := List.any_eq_true.mp b
      have u : S.owner t.castSucc = i := by simpa using h
      rw [←u] at m
      exact Nat.not_lt_of_ge (all t) (spare.mp m)

theorem covers.eq (h : covers p q) (g : covers q p) : p = q := by
  funext j
  apply Fin.ext
  cases j using Fin.lastCases
  · exact Nat.le_antisymm h.2 g.2
  rename_i t
  exact Nat.le_antisymm (g.1 t) (h.1 t)

theorem overlap (q0 : staffed (trial S p) T.invite (plan q) k = false)
    (p0 : staffed (trial T q) S.invite (plan p) k = false) : S.invite = T.invite ∧ p = q := by
  have e : S.invite = T.invite := by
    funext i
    cases y : S.invite i <;> cases v : T.invite i
    · rfl
    · exact Bool.noConfusion (q0.symm.trans (outsider v y))
    · exact Bool.noConfusion (p0.symm.trans (outsider y v))
    · rfl
  rw [←e] at q0
  rw [e] at p0
  exact ⟨e,(vacant.mp q0).eq (vacant.mp p0)⟩

end Pinwheel.Collective.Dispatch
