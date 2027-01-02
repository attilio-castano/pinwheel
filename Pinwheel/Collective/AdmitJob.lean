import Pinwheel.Collective.AdmitGreedy
import Pinwheel.Collective.InhibitClear

/-! Lowering one ordered request to a strobe and the privately held conflict rows. -/
namespace Pinwheel.Collective.Admit

open Inhibit

variable {i j k m n t b : Nat} {e : Graph} {r : Request}
  {g : Group Nat} {h : List Nat} {s : States Nat}

def job (e : Graph) (r : Request) (j : Nat) : Command Nat :=
  ⟨true,r j,fun i => i == j,fun i => conflict e i j⟩

def holds (e : Graph) (h : List Nat) (s : States Nat) :=
  ∀ i, muted (s i) = blocked e h i

def allJobs (g : Group Nat) (n : Nat) := ∀ j, j < n → j ∈ g

def slots (e : Graph) (r : Request) (n : Nat) := (List.range n).map (job e r)

theorem answer (good : holds e h s) (here : j ∈ g) (r : Request) :
    yes g (job e r j) s = admit e r h j := by
  apply Bool.eq_iff_iff.mpr
  simp [yes,listens,speaks,job,admit]
  have hj := good j
  grind

theorem anchor (good : holds e h s) (zero : 0 ∈ g) (r : Request) (j : Nat) :
    present g (job e r j) s = true := by
  apply List.any_eq_true.mpr
  refine ⟨0,zero,?_⟩
  simp [listens,job,good 0,blocked,conflict]

theorem holds.step (good : holds e h s) (here : j ∈ g) (zero : 0 ∈ g) (r : Request) :
    holds e (add (admit e r h j) j h) (next g (job e r j) s) := by
  intro i
  unfold next
  rw [tail_pins,anchor good zero,answer good here,good i]
  cases a : admit e r h j <;> simp [job,add,blocked,Bool.or_comm]

theorem slots_next (e : Graph) (r : Request) (n : Nat) :
    slots e r (n+1) = slots e r n ++ [job e r n] := by
  simp [slots,List.range_succ]

theorem result (e : Graph) (r : Request) (here : allJobs g n) :
    holds e (greedy e r n) (play g initial (slots e r n)).finish := by
  induction n
  · intro i
    simp [initial,greedy,slots,play,muted,blocked]
  · rename_i n ih
    rw [greedy,slots_next,concat]
    exact (ih (fun j lt => here j (by omega))).step (here n (by omega))
      (here 0 (by omega)) r

def decisions (e : Graph) (r : Request) (n : Nat) :=
  (List.range n).map (fun j => admit e r (greedy e r j) j)

theorem answers (e : Graph) (r : Request) (here : allJobs g n) :
    (play g initial (slots e r n)).words = decisions e r n := by
  induction n
  · simp [decisions,slots,play]
  · rename_i n ih
    have old : allJobs g n := fun j lt => here j (by omega)
    rw [slots_next,concat]
    simp [chain,play,ih old,answer (result e r old) (here n (by omega)),decisions,List.range_succ]

theorem count (e : Graph) (r : Request) (n : Nat) :
    (decisions e r n).count true = (greedy e r n).length := by
  induction n
  · simp [decisions,greedy]
  · rename_i n ih
    have a : decisions e r (n+1) = decisions e r n ++ [admit e r (greedy e r n) n] :=
      by simp [decisions,List.range_succ]
    rw [a,List.count_append,ih,greedy]
    cases admit e r (greedy e r n) n <;> simp [add]

def plan (e : Graph) (r : Request) (n : Nat) := slots e r n ++ [reset]

theorem record (e : Graph) (r : Request) (here : allJobs g n) :
    (play g initial (plan e r n)).words = decisions e r n ++ [false] := by
  unfold plan
  rw [concat]
  simp [chain,play,answers e r here,(quiet g _ reset rfl).2.1]

end Pinwheel.Collective.Admit
