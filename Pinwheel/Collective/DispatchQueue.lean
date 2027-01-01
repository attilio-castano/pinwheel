import Pinwheel.Collective.OpportunityProgram
import Pinwheel.Collective.AdmitCost
import Pinwheel.Collective.Trit

/-! At each job appoint the best available bidder or use one local fallback.
Only this bidder leaves the pool. A prebooking consumes no fleet capacity. -/
namespace Pinwheel.Collective.Dispatch

abbrev Matrix (n s : Nat) := Fin n → Nat → Fin (2^s)
abbrev Pool (n : Nat) := Fin n → Bool
abbrev Price (s : Nat) := Fin (2^s+1)
abbrev Offer (s : Nat) := Option (Price s)
abbrev Plan (s : Nat) := Nat → Offer s
abbrev Word := Nat → Bool
abbrev Test := Word → Bool

variable {n s j k t m b L : Nat} {v : Fin n} {x y : Matrix n s} {a : Pool n}
  {r : Price s} {d : Plan s} {u w : Word} {f : Test}

def sole (v : Fin n) : Pool n := fun i => i == v

def better (x : Matrix n s) (j : Nat) (i v : Fin n) :=
  decide (x v j < x i j) || (x v j == x i j && decide (v < i))

def takes (x : Matrix n s) (j : Nat) (a : Pool n) (p : Offer s) (v : Fin n) :=
  match p with
  | none => false
  | some r => a v && decide (r.val ≤ (x v j).val) &&
      !(List.finRange n).any (fun i => a i && better x j i v)

def keep (x : Matrix n s) (j : Nat) (a : Pool n) (p : Offer s) : Pool n :=
  fun v => a v && !takes x j a p v

def before (x : Matrix n s) (a : Pool n) (d : Plan s) : Nat → Pool n
  | 0 => a
  | j+1 => keep x j (before x a d j) (d j)

def staffed (x : Matrix n s) (a : Pool n) (d : Plan s) : Word :=
  fun j => (d j).isNone || (List.finRange n).any (takes x j (before x a d j) (d j))

def force (s : Nat) (b : Bool) : Offer s :=
  if b then none else some (Fin.last _)

def isolated (v : Fin n) (a : Pool n) := ∀ i, a i = true → i = v

theorem present {p : Offer s} (q : takes x j a p v = true) : a v = true := by
  cases p <;> simp [takes] at q
  exact q.1.1

theorem solitary : isolated v (before x (sole v) d j) := by
  induction j
  · intro i m
    simpa [before,sole] using m
  rename_i j ih
  intro i m
  exact ih i (Bool.and_eq_true_iff.mp m).1

theorem fixed (b : Bool) : takes x j a (force s b) v = false := by
  cases b
  · have h := Nat.not_le_of_gt (x v j).isLt
    simp [force,takes,h]
  · rfl

theorem frozen {b : Bool} (p : d j = force s b) :
    before x a d (j+1) = before x a d j ∧ staffed x a d j = b := by
  constructor
  · funext i
    simp [before,keep,p,fixed]
  · have q : (List.finRange n).any (takes x j (before x a d j) (force s b)) = false := by
      apply Bool.eq_false_iff.mpr
      intro eq
      obtain ⟨i,_,h⟩ := List.any_eq_true.mp eq
      simp [fixed] at h
    rw [staffed,p,q]
    cases b <;> rfl

theorem gap (h : j ≤ k) (q : ∀ t, j ≤ t → t < k → ∃ b, d t = force s b) :
    before x a d k = before x a d j := by
  induction h
  · rfl
  rename_i k le ih
  obtain ⟨b,e⟩ := q k le (by omega)
  rw [(frozen e).1, ih (fun t m n => q t m (by omega))]

theorem only (h : isolated v a) :
    takes x j a (some r) v = (a v && decide (r.val ≤ (x v j).val)) := by
  have q : (List.finRange n).any (fun i => a i && better x j i v) = false := by
    apply Bool.eq_false_iff.mpr
    intro eq
    obtain ⟨i,_,p⟩ := List.any_eq_true.mp eq
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp p
    rw [h i b] at c
    simp [better] at c
  simp [takes,q]

theorem active (p : d j = some r) :
    staffed x (sole v) d j = (before x (sole v) d j v && decide (r.val ≤ (x v j).val)) := by
  have h := solitary (x:=x) (v:=v) (d:=d) (j:=j)
  rw [←only h,staffed,p]
  simp only [Option.isNone_some,Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,_,m⟩
    rwa [h i (present m)] at m
  · exact fun m => ⟨v,List.mem_finRange _,m⟩

theorem removed (p : d j = some r) : before x (sole v) d (j+1) v =
    (before x (sole v) d j v && !decide (r.val ≤ (x v j).val)) := by
  rw [before,keep,p,only solitary]
  cases before x (sole v) d j v <;> simp

theorem start (q : ∀ t, t < j → ∃ b, d t = force s b) : before x (sole v) d j v = true := by
  rw [gap (j:=0) (by omega) (fun t _ h => q t h)]
  simp [before,sole]

def replace (u : Word) (j : Nat) (b : Bool) : Word := fun t => if t = j then b else u t

def Sensitive (f : Test) (j : Nat) := ∃ u, f (replace u j true) ≠ f (replace u j false)

def Horizon (f : Test) (L : Nat) := ∀ u w, (∀ j < L, u j = w j) → f u = f w

def Last (f : Test) (L : Nat) := Horizon f L ∧ (L = 0 ∨ Sensitive f (L-1))

def probe (j : Nat) (r : Price s) (u : Word) : Plan s :=
  fun t => if t = j then some r else force s (u t)

def delayed (j k : Nat) (r : Price s) (u : Word) : Plan s :=
  fun t => if t = j then some r else if t = k then some 0 else force s (u t)

def compare (x : Matrix n s) (v : Fin n) (j : Nat) (r : Price s) :=
  decide (r.val ≤ (x v j).val)

theorem overwrite : replace u j (u j) = u := by
  funext i
  by_cases q : i = j <;> simp [replace,q]

theorem ignore (p : ¬Sensitive f j) (b c : Bool) : f (replace u j b) = f (replace u j c) := by
  have e : f (replace u j true) = f (replace u j false) := Classical.byContradiction fun q => p ⟨u,q⟩
  cases b <;> cases c <;> simp [e]

theorem away (p : ¬Sensitive f j) (q : ∀ t, t ≠ j → w t = u t) : f w = f u := by
  have e : w = replace u j (w j) := by
    funext t
    by_cases h : t = j <;> simp [replace,h,q]
  rw [e,ignore p (w j) (u j),overwrite]

theorem last_iff : Last f L ↔ Horizon f L ∧ ∀ k < L, ¬Horizon f k := by
  constructor
  · rintro ⟨h,q⟩
    refine ⟨h,?_⟩
    intro k b u
    rcases q with rfl|⟨w,m⟩
    · omega
    exact m (u _ _ (fun j p => by simp [replace,show j ≠ L-1 by omega]))
  rintro ⟨h,q⟩
  refine ⟨h,?_⟩
  by_cases e : L = 0
  · exact .inl e
  right
  apply Classical.byContradiction
  intro p
  apply q (L-1) (by omega)
  intro u w h0
  rw [←overwrite (u:=u) (j:=L-1), ignore p _ (w (L-1))]
  apply h
  intro j m
  by_cases z : j = L-1
  · simp [z,replace]
  · simp [replace,z,h0 j (by omega)]

theorem direct : staffed x (sole v) (probe j r u) = replace u j (compare x v j r) := by
  funext t
  by_cases e : t = j
  · subst t
    have l : before x (sole v) (probe j r u) j v = true := by
      apply start
      intro t k
      exact ⟨u t,if_neg (by omega)⟩
    rw [active (r:=r) (by simp [probe]),l,Bool.true_and]
    simp [replace,compare]
  · rw [replace,if_neg e]
    exact (frozen (show probe j r u t = force s (u t) from if_neg e)).2

theorem contingent (b : j < k) :
    staffed x (sole v) (delayed j k r u) k = !compare x v j r := by
  have l : before x (sole v) (delayed j k r u) j v = true := by
    apply start
    intro t m
    exact ⟨u t,by simp [delayed,show t ≠ j by omega,show t ≠ k by omega]⟩
  have g : ∀ t, j+1 ≤ t → t < k → ∃ e, delayed j k r u t = force s e := by
    intro t p q
    exact ⟨u t,by simp [delayed,show t ≠ j by omega,show t ≠ k by omega]⟩
  rw [active (r:=0) (by simp [delayed,Nat.ne_of_gt b]),gap b g,
    removed (r:=r) (by simp [delayed]),l]
  simp [compare]

theorem delayed_bit (b : j < k) (p : ¬Sensitive f j) :
    f (staffed x (sole v) (delayed j k r u)) = f (replace u k (!compare x v j r)) := by
  apply away p
  intro t h
  by_cases e : t = k
  · subst t
    rw [contingent b]
    simp [replace]
  · rw [replace,if_neg e]
    exact (frozen (show delayed j k r u t = force s (u t) by simp [delayed,h,e])).2

theorem visible (p : Last f L) (lt : j < L)
    (q : ∀ d, f (staffed x (sole v) d) = f (staffed y (sole v) d)) :
    compare x v j r = compare y v j r := by
  by_cases e : Sensitive f j
  · obtain ⟨u,ne⟩ := e
    have k := q (probe j r u)
    rw [direct,direct] at k
    cases i : compare x v j r <;> cases l : compare y v j r <;> simp [i,l] at k ⊢ <;> grind
  obtain ⟨_,z⟩ := p
  rcases z with rfl|w
  · omega
  have b : j < L-1 := by
    have : j ≠ L-1 := by rintro rfl; contradiction
    omega
  obtain ⟨u,ne⟩ := w
  have k := q (delayed j (L-1) r u)
  rw [delayed_bit b e,delayed_bit b e] at k
  cases i : compare x v j r <;> cases l : compare y v j r <;> simp [i,l] at k ⊢ <;> grind

theorem score (p : Last f L) (lt : j < L)
    (q : ∀ d, f (staffed x (sole v) d) = f (staffed y (sole v) d)) : x v j = y v j := by
  have i := visible (r:=(x v j).castSucc) p lt q
  have k := visible (r:=(y v j).castSucc) p lt q
  simp [compare] at i k
  exact Fin.ext (by omega)

theorem next_same (e : ∀ i, x i j = y i j) :
    takes x j a (d j) = takes y j a (d j) := by
  funext i
  cases d j <;> simp [takes,better,e]

theorem before_same (e : ∀ j < L, ∀ i, x i j = y i j) (lt : t ≤ L) :
    before x a d t = before y a d t := by
  induction t
  · rfl
  rename_i j ih
  rw [before,before,ih (by omega)]
  funext i
  rw [keep,keep,next_same (e j lt)]

theorem same (p : Horizon f L) (e : ∀ j < L, ∀ i, x i j = y i j) :
    f (staffed x a d) = f (staffed y a d) := by
  apply p
  intro j lt
  rw [staffed,staffed,before_same e (Nat.le_of_lt lt),next_same (e j lt)]

end Pinwheel.Collective.Dispatch
