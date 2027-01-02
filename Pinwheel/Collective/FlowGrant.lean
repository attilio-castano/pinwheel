import Pinwheel.Collective.FlowQueue
import Pinwheel.Collective.FlowListen

/-! Consume a direct register using the private conflict graph.
One slot per job. The vote deciding membership also blocks its
later neighbors. Reading it does not require another slot. -/
namespace Pinwheel.Collective.Flow.Repair

open Duplex
open Screen (Mask nobody everybody enroll)
open Admit (Graph Request)

variable {n j k : Nat} {a r : Request} {b e : Graph}

def askJob (n j : Nat) : Mask (Site n)
  | none => false
  | some i => i.val == j

def neighbors (n : Nat) (e : Graph) (j : Nat) : Mask (Site n)
  | none => false
  | some i => Admit.conflict e i.val j

def contest (n : Nat) (e : Graph) (j : Nat) :=
  issue false false ⟨askJob n j,neighbors n e j⟩

def priority (n : Nat) (e : Graph) (k : Nat) := (List.range k).map (contest n e)

def eligible (e : Graph) (r : Request) (k : Nat) := Admit.admit e r (Admit.greedy e r k)

def granted (n : Nat) (e : Graph) (r : Request) : Request :=
  fun j => decide (j ∈ Admit.greedy e r n)

def roster (n : Nat) (e : Graph) (r : Request) (k : Nat) := enroll (jobs n (eligible e r k))

theorem job_ack (h : j < n) :
    any (group n) (enroll (jobs n r)) (askJob n j) = r j := by
  have e : askJob n j = fun i => i == some (⟨j,h⟩ : Fin n) := by
    funext i
    cases i
    · rfl
    rename_i i
    apply Bool.eq_iff_iff.mpr
    simp [askJob,Fin.ext_iff]
  rw [e]
  apply Bool.eq_iff_iff.mpr
  simp [any_iff,group,enroll,Screen.showAt,nobody,jobs]

theorem next_job :
    eligible e r (k+1) j =
      (eligible e r k j && !(eligible e r k k && Admit.conflict e j k)) := by
  simp only [eligible,Admit.greedy]
  generalize Admit.greedy e r k = l
  cases z : Admit.admit e r l k <;> simp [Admit.add,Admit.admit,Admit.blocked] <;> grind

theorem acted (l : k < n) :
    step (group n) (contest n e k) (roster n e r k) = roster n e r (k+1) := by
  funext i
  rw [roster,roster,contest,change,job_ack l]
  cases i
  · cases eligible e r k k <;> rfl
  rename_i i
  simp only [enroll,Screen.showAt,nobody,jobs,next_job,neighbors]
  grind [effect,free,mark]

theorem legal : Valid (priority n e k) := by
  intro x m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact .inl rfl

theorem extend : priority n e (k+1) = priority n e k ++ [contest n e k] := by
  simp [priority,List.range_succ]

theorem after_jobs (l : k ≤ n) :
    finish (group n) (enroll (jobs n r)) (priority n e k) = roster n e r k := by
  induction k
  · have z : eligible e r 0 = r := by funext i; simp [eligible,Admit.greedy,Admit.admit,Admit.blocked]
    rw [roster,z]
    rfl
  rename_i k ih
  rw [extend,finish_append,ih (by omega),finish_cons,acted (by omega)]
  rfl

theorem locked : roster n e r n = enroll (jobs n (granted n e r)) := by
  unfold roster
  congr 1
  funext i
  cases i
  · rfl
  rename_i i
  change eligible e r n i.val = granted n e r i.val
  apply Bool.eq_iff_iff.mpr
  rw [eligible,granted,decide_eq_true_eq,Admit.maximal]
  simp [Admit.chosen,i.isLt]

theorem decided (l : k ≤ n) :
    (run (group n) (enroll (jobs n r)) (priority n e k)).words.map Pair.left =
      Admit.decisions e r k := by
  induction k
  · rfl
  rename_i k ih
  rw [extend,compose,append]
  simp only [run,List.map_append,List.map_cons,List.map_nil,ih (by omega)]
  rw [show (run (group n) (enroll (jobs n r)) (priority n e k)).finish = _ from
      after_jobs (n:=n) (e:=e) (r:=r) (k:=k) (by omega),contest,roster,early_vote,job_ack (by omega)]
  simp [Admit.decisions,List.range_succ,eligible]

theorem selected (h : j < n) :
    Listen.Gives (group n) (enroll (jobs n r)) (priority n e n)
      (enroll (jobs n (granted n e r))) j (granted n e r j) .early := by
  refine ⟨_,ordered_macro legal,(after_jobs (Nat.le_refl n)).trans locked,?_⟩
  have z := congrArg (fun w => w[j]?) (decided (r:=r) (e:=e) (Nat.le_refl n))
  simp only [Admit.decisions,List.getElem?_map,List.getElem?_range,h,Option.map_some] at z
  obtain ⟨y,k,u⟩ := Option.map_eq_some_iff.mp z
  refine ⟨y,k,?_⟩
  change y.left = _
  rw [u,granted]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,Admit.member e r h]

theorem assigned :
    Moves (group n) (enroll (jobs n r)) (priority n e n)
      (enroll (jobs n (granted n e r))) := by
  exact ordered_move legal ((after_jobs (Nat.le_refl n)).trans locked)

theorem count :
    ((run (group n) (enroll (jobs n r)) (priority n e n)).words.map Pair.left).count true =
      (Admit.greedy e r n).length := by
  rw [decided (Nat.le_refl n),Admit.count]

end Pinwheel.Collective.Flow.Repair
