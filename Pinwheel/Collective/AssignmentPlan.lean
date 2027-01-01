import Pinwheel.Collective.AssignmentRounds

/-! Compile one threshold from each listener into every round of a single public sort. -/
namespace Pinwheel.Collective.Assignment

open Standings (Field Member Column Live digit retire load enter)
open Duplex (Action Pair States Phase Offer vote next offers off play initial full)
open Inhibit (Group)

variable {ι : Type} {g : Group ι} {c o a h : Field ι} {i j : ι} {s t : States ι}
  {p : Column ι} {d k n m x y : Nat}
variable {q : Pulse ι} {e : Event ι} {es fs : List (Event ι)}
variable {ps : List (Pulse ι)} {rs : List (List (Pulse ι))}
variable {f : ι → Nat} {zs ys xs : List Nat}

def light : Nat → Nat → List Bool
  | 0,_ => []
  | d+1,n => decide (0 < n) :: light d (n-1)

def prepare : List (Column ι) → (ι → Nat) → List (Pulse ι)
  | [],_ => []
  | p::cs,b => ⟨p,fun i => decide (0 < b i),Standings.always⟩ :: prepare cs (fun i => b i - 1)

def script (us : List (Field ι)) (plans : List (ι → Nat)) :=
  plans.map (prepare (Standings.mark Standings.always us))

def demand (plans : List (ι → Nat)) (i : ι) := plans.map (fun b => b i)

def Plan (d : Nat) (ys : List Nat) :=
  Ordered ys ∧ ∀ y ∈ ys, 1 ≤ y ∧ y ≤ d

variable {b : ι → Nat} {plans : List (ι → Nat)} {us : List (Field ι)}
  {cs : List (Column ι)}

theorem projectPlan : asks (prepare cs b) = cs := by
  induction cs generalizing b
  · rfl
  rename_i p cs ih
  exact congrArg (List.cons p) (ih (b:=fun i => b i - 1))

theorem drive : marks (prepare cs b) i = light cs.length (b i) := by
  induction cs generalizing b
  · rfl
  rename_i p cs ih
  exact congrArg (List.cons (decide (0 < b i))) (ih (b:=fun j => b j - 1))

theorem contest : slots (script us plans) = Standings.dense us plans.length := by
  induction plans
  · rfl
  rename_i b plans ih
  change asks (prepare _ b) :: slots (script us plans) = _
  rw [projectPlan,ih,List.length_cons]
  simp [Standings.dense,Standings.ask,List.replicate_succ]

theorem aligned : Standings.Aligned us.length (Standings.label us) (slots (script us plans)) := by
  rw [contest]
  intro p h
  simp [Standings.dense,Standings.ask] at h
  rw [h.2]
  exact Standings.valid

theorem pattern : choices (script us plans) i =
    (demand plans i).map (light us.length) := by
  simp [choices,demand,script,Function.comp_def,drive,Standings.valid.1]

theorem reading (le : n ≤ d) : score (light d n) y = min y n := by
  induction d generalizing n y
  · have h : n = 0 := by omega
    simp [light,score,h]
  rename_i d ih
  cases y
  · simp [score]
  rename_i y
  have v := ih (n:=n-1) (y:=y) (by omega)
  unfold score at v ⊢
  rw [light,List.take_succ_cons,List.countP_cons,v]
  simp
  split <;> omega

theorem overlap (plan : Plan d ys) :
    evaluate (ys.map (light d)) xs = shared xs ys := by
  induction ys generalizing xs
  · simp [evaluate,shared]
  rename_i y ys ih
  cases xs
  · simp [evaluate,shared]
  rename_i x xs
  have p : Plan d ys := ⟨plan.1.tail,fun a h => plan.2 _ (List.mem_cons_of_mem _ h)⟩
  have e := reading (y:=x) (plan.2 y List.mem_cons_self).2
  specialize ih (xs:=xs) p
  simp only [evaluate,shared,List.map_cons,List.zipWith_cons_cons,List.sum_cons] at ih ⊢
  rw [e,ih]

theorem allPrepared : direct (prepare cs b) i := by
  induction cs generalizing b
  · simp [direct,prepare]
  rename_i p cs ih
  intro q h
  rw [prepare] at h
  rcases List.mem_cons.mp h with rfl|r
  · rfl
  · exact ih q r

theorem continuous : allOn (script us plans) i := by
  intro ps h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  exact allPrepared

theorem balances (z : Roles g c o) (hi : Member g o i)
    (p : Plan us.length (demand plans i)) :
    let w := tape c o a (script us plans)
    let levels := supplyList us.length plans.length (Standings.listOf g c a us)
    w.length - Standings.rLeft g w i = 1 + shared levels (demand plans i) ∧
    Standings.dLeft g w i = 1 + levels.sum := by
  have e := reader (a:=a) z hi (Standings.label_fit us) (aligned (plans:=plans)) continuous
  dsimp only at e
  rw [pattern,overlap p,show (script us plans).length = plans.length by simp [script]] at e
  exact e

end Pinwheel.Collective.Assignment
