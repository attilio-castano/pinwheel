import Pinwheel.Collective.RevivalOptimal

/-! A straight-line language of conditional functions. No live addresses enter the program compiler. -/
namespace Pinwheel.Collective.Revival

open Inhibit

variable {ι : Type} {g xs ys : List ι} {x y i j : ι} {u : Command ι}
  {s : States ι} {w v : List (Command ι)} {f : ι → ι} {enable : Bool}
  [DecidableEq ι] {a b c : Option ι}

structure Call (ι : Type) where
  func : ι → ι
  apply : Bool

def move (op : Call ι) (x : ι) := if op.apply then op.func x else x

def evaluate (x : ι) : List (Call ι) → ι
  | [] => x
  | op::ops => evaluate (move op x) ops

def lowerCalls (g : List ι) (ops : List (Call ι)) :=
  ops.flatMap fun op => table g op.func op.apply

def slots (g : List ι) (ops : List (Call ι)) :=
  (ops.map fun op => cost (destinations g op.func).length).sum

def legal (g : List ι) (ops : List (Call ι)) := ∀ op ∈ ops, closed g op.func

variable {op : Call ι} {ops : List (Call ι)}

omit [DecidableEq ι] in
theorem run_append (g : List ι) (s : Live ι) (w v : List (Command ι)) :
    run g s (w++v) = run g (run g s w) v := by
  induction w generalizing s
  · rfl
  · rename_i u w ih
    simp [run,ih]

theorem call (h : closed g op.func) : Implements g (move op) (table g op.func op.apply) := by
  obtain ⟨f,b⟩ := op
  cases b
  · exact passive g f
  · exact active h

theorem lengths (g : List ι) (ops : List (Call ι)) :
    (lowerCalls g ops).length = slots g ops ∧ data (lowerCalls g ops) := by
  induction ops
  · simp [lowerCalls,slots,data]
  · rename_i op ops ih
    have h := table_size g op.func op.apply
    obtain ⟨a,b⟩ := ih
    unfold lowerCalls slots at *
    simp [h.2,a,data]
    grind [data]

theorem execute (ok : legal g ops) (hx : x ∈ g) :
    evaluate x ops ∈ g ∧ run g (hot x) (lowerCalls g ops) = hot (evaluate x ops) := by
  induction ops generalizing x
  · exact ⟨hx,rfl⟩
  · rename_i op ops ih
    have link := ok op (by simp)
    have mem : move op x ∈ g := by unfold move; split; exact link _ hx; exact hx
    have tail := ih (fun e inside => ok e (List.mem_cons_of_mem _ inside)) mem
    simp only [lowerCalls,List.flatMap_cons,run_append,(call link).2 x hx,evaluate]
    exact tail

end Pinwheel.Collective.Revival
