import Pinwheel.Collective.FlowFusion

/-! Questions addressed to a live pool. The result simultaneously marks
listeners. An optional early filler pays a relay credit in a late vote. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι α : Type} {g : List ι} {s : Pool ι} {i : ι} {b pay : Bool}
  {ops : List (Action ι)} {u : Action ι}

structure Vote (ι : Type) where
  speakers : ι → Bool
  listeners : ι → Bool

/-- Choose the late channel if b. An early filler has no listening sites. -/
def issue (b pay : Bool) (v : Vote ι) : Action ι :=
  ⟨fun i => if v.speakers i then (if b then .right else .left)
    else if b && pay then .left else .silent,
   fun i => if b then ⟨false,v.listeners i⟩ else ⟨v.listeners i,false⟩,full⟩

def any (g : List ι) (s : Pool ι) (q : ι → Bool) :=
  g.any (fun i => free (s i) && q i)

def mark (b : Bool) := if b then Hold.late else Hold.early

def effect (b : Bool) (h : Hold) (y : Bool) :=
  if free h && y then mark b else h

def finish (g : List ι) (s : Pool ι) (ops : List (Action ι)) := (run g s ops).finish

variable {v : Vote ι}

theorem any_iff {q : ι → Bool} : any g s q = true ↔ ∃ i ∈ g, s i = .ready ∧ q i = true := by
  simp [any,free]

theorem finish_cons : finish g s (u :: ops) = finish g (step g u s) ops := by
  rfl

theorem finish_append {xs ys : List (Action ι)} :
    finish g s (xs ++ ys) = finish g (finish g s xs) ys := by
  rw [finish,compose]
  rfl

theorem early_vote : (answers g (issue false pay v) s).left = any g s v.speakers := by
  unfold answers any
  dsimp only
  congr 1
  funext i
  unfold send issue
  dsimp only
  cases free (s i) <;> cases v.speakers i <;> rfl

theorem late_vote : (answers g (issue true pay v) s).right = any g s v.speakers := by
  unfold answers any
  dsimp only
  congr 1
  funext i
  unfold send issue
  dsimp only
  cases free (s i) <;> cases v.speakers i <;> cases pay <;> rfl

theorem change : step g (issue b pay v) s i =
    effect b (s i) (any g s v.speakers && v.listeners i) := by
  rw [step]
  cases b
  · rw [←early_vote (pay:=pay)]
    cases s i <;> simp [issue,advance,effect,mark,full,free]
  rw [←late_vote (pay:=pay)]
  cases s i <;> simp [issue,advance,effect,mark,full,free]

def batch (b pay : Bool) (vs : List (Vote ι)) := vs.map (issue b pay)

def Independent (vs : List (Vote ι)) :=
  ∀ q ∈ vs, ∀ r ∈ vs, ∀ i, q.speakers i = true → r.listeners i = false

def hit (g : List ι) (s : Pool ι) (vs : List (Vote ι)) (i : ι) :=
  vs.any (fun v => any g s v.speakers && v.listeners i)

variable {vs : List (Vote ι)}

theorem valid_batch : Valid (batch b pay vs) := by
  intro u m
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
  exact .inl rfl

theorem hit_iff : hit g s vs i = true ↔
    ∃ t ∈ vs, (∃ j ∈ g, s j = .ready ∧ t.speakers j = true) ∧ t.listeners i = true := by
  simp [hit,any_iff]

theorem effect_add (x : Hold) (a b c : Bool) :
    effect c (effect c x a) b = effect c x (a || b) := by
  cases x <;> cases a <;> cases b <;> cases c <;> rfl

theorem preserved (e : Independent (v::vs)) :
    hit g (step g (issue b pay v) s) vs i = hit g s vs i := by
  have a (u : Vote ι) (m : u ∈ vs) (j : ι) (z : u.speakers j = true) :
      step g (issue b pay v) s j = s j := by
    rw [change, e u (List.mem_cons_of_mem _ m) v List.mem_cons_self j z]
    simp [effect]
  apply Bool.eq_iff_iff.mpr
  rw [hit_iff,hit_iff]
  grind

theorem matrix (h : Independent vs) : finish g s (batch b pay vs) i = effect b (s i) (hit g s vs i) := by
  induction vs generalizing s
  · simp [finish,batch,run,effect,hit]
  rename_i v vs ih
  have p : Independent vs := fun q m r e => h q (List.mem_cons_of_mem _ m) r (List.mem_cons_of_mem _ e)
  rw [batch,List.map_cons,finish_cons,←batch,ih p,preserved h,change,effect_add]
  rfl

end Pinwheel.Collective.Flow
