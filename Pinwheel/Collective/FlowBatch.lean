import Pinwheel.Collective.FlowVote

/-! An independent batch has a simple extensional interface. Apply it to the
specified voters and ignore their order when computing the resulting pool. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι α : Type} {g : List ι} {s : Pool ι} {i : ι} {b pay : Bool}
  {vs : List (Vote ι)} {v : Vote ι}

def Covers (g : List α) := ∀ i, i ∈ g

def Apart (t : α → Vote ι) :=
  ∀ x y i, (t x).speakers i = true → (t y).listeners i = false

def reaches (s : Pool ι) (t : α → Vote ι) (j : ι) :=
  ∃ x i, s i = .ready ∧ (t x).speakers i = true ∧ (t x).listeners j = true

variable {xs : List α} {t : α → Vote ι} {r : Bool}

theorem Apart.independent (h : Apart t) : Independent (xs.map t) := by
  intro a p d q i
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp p
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp q
  exact h x y i

theorem reached (h : Covers g) (k : Covers xs) :
    hit g s (xs.map t) i = true ↔ reaches s t i := by
  rw [hit_iff]
  constructor
  · rintro ⟨v,m,⟨j,_,a,e⟩,q⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact ⟨x,j,a,e,q⟩
  rintro ⟨x,j,a,e,q⟩
  exact ⟨t x,List.mem_map_of_mem (k x),⟨j,h j,a,e⟩,q⟩

theorem apply_batch (h : Covers g) (k : Covers xs) (z : Apart t)
    (e : reaches s t i ↔ r = true) :
    finish g s (batch b pay (xs.map t)) i = effect b (s i) r := by
  rw [matrix z.independent,Bool.eq_iff_iff.mpr ((reached h k).trans e)]

theorem changed_iff (h : Covers g) (k : Covers xs) (z : Apart t) :
    finish g s (batch b pay (xs.map t)) i = .ready ↔ s i = .ready ∧ ¬reaches s t i := by
  rw [matrix z.independent,←reached h k]
  cases b <;> cases s i <;> cases hit g s (xs.map t) i <;> decide +kernel

/-- End a sequence of early votes by releasing late holds.
Only an empty sequence needs an extra slot. -/
def flush : Pair := ⟨true,false⟩

def commit : List (Vote ι) → List (Action ι)
  | [] => [rest flush]
  | [q] => [fuse (issue false false q) flush]
  | q::r::qs => issue false false q :: commit (r::qs)

theorem valid_commit : Valid (commit vs) := by
  induction vs
  · rw [commit,valid_cons]
    exact ⟨.inl rfl,by simp [Valid]⟩
  rename_i q vs ih
  cases vs
  · rw [commit,valid_cons]
    exact ⟨.inl rfl,by simp [Valid]⟩
  rw [commit,valid_cons]
  exact ⟨.inl rfl,ih⟩

theorem length_commit : (commit vs).length = max 1 vs.length := by
  induction vs
  · rfl
  rename_i q vs ih
  cases vs
  · rfl
  rw [commit,List.length_cons,ih]
  simp <;> omega

theorem commit_step : finish g s (commit vs) = step g (rest flush) (finish g s (batch false false vs)) := by
  induction vs generalizing s
  · rfl
  rename_i q vs ih
  cases vs
  · have a : allowed (issue false false q) flush := by
      simp [allowed,issue,flush]
      grind
    rw [commit,finish_cons,←fuse_step a]
    rfl
  rw [commit,finish_cons,ih]
  rfl

def wipe : Pair := ⟨false,true⟩

theorem step_wipe : step g (rest wipe) s i = if s i = .late then .late else .ready := by
  rw [step,quiet]
  cases s i <;> rfl

theorem step_flush : step g (rest flush) s i = if s i = .early then .early else .ready := by
  rw [step,quiet]
  cases s i <;> rfl

theorem order_free (h : Independent vs) {us : List (Vote ι)} (e : ∀ t, t ∈ vs ↔ t ∈ us) :
    finish g s (batch b pay vs) = finish g s (batch b pay us) := by
  have k : Independent us := fun x p y q => h x ((e x).mpr p) y ((e y).mpr q)
  funext i
  have m : hit g s vs i = hit g s us i := by
    apply Bool.eq_iff_iff.mpr
    simp only [hit_iff,e]
  rw [matrix h,matrix k,m]

def deny (b : Bool) : Vote Bool := ⟨fun i => i == b,fun i => i != b⟩

def eitherOrder (b : Bool) :=
  finish [false,true] (fun _ => .ready) (batch false false [deny b,deny (!b)])

theorem order_matters : eitherOrder false false = .ready ∧ eitherOrder true false = .early := by
  decide +kernel

end Pinwheel.Collective.Flow
