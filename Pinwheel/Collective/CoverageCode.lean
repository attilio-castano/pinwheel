import Pinwheel.Collective.CalendarCode

/-! Three symbols per distributed membership test. The phase remembers
both the preceding group's result and whether any request is still
missing. A common word folds that phase into the two match budgets. -/
namespace Pinwheel.Collective.Feedback.Coverage

open Weight (charge charge_append)
open Calendar (runs last edge)

def mark (p : Bool) : Drain.Row := if p then 1 else 0
def state (p : Bool) := Index.entry (mark p).val

def tag (p ok : Bool) := Index.entry
  (if ok then if p then 20 else 13 else if p then 5 else 26)

def init := digits 2 0
def arm := digits 6 40
def test (b : Bool) := digits 3 (if b then 0 else 4)
def close := digits 12 1811

def scan (xs : List Bool) := xs.flatMap test
def group (xs : List Bool) := scan xs ++ close
def data (gs : List (List Bool)) := gs.flatMap (fun xs => arm ++ group xs)
def packet (xs : List Bool) (gs : List (List Bool)) := init ++ group xs ++ data gs

def results (gs : List (List Bool)) := gs.map (·.all id)
def tests (gs : List (List Bool)) := (gs.map List.length).sum

variable (p ok : Bool) (xs : List Bool) (gs : List (List Bool))

theorem single : ∀ p ok b,
    run (tag p ok) (test b) = tag p (ok && b) ∧
    charge false (tag p ok) (test b) = 2 ∧
    charge true (tag p ok) (test b) = 1 := by
  decide +kernel

theorem collapse : ∀ p ok,
    run (tag p ok) close = state ok ∧
    charge false (tag p ok) close + ok.toNat =
      6 + 2*ok.toNat + edge p ok + p.toNat ∧
    charge true (tag p ok) close = 4 := by
  decide +kernel

theorem again : ∀ p,
    run (state p) arm = tag p true ∧
    charge false (state p) arm = 3 ∧ charge true (state p) arm = 1+p.toNat := by
  decide +kernel

theorem start :
    run first init = tag false true ∧
    charge false first init = 1 ∧ charge true first init = 1 := by
  decide +kernel

theorem tested :
    run (tag p ok) (scan xs) = tag p (ok && xs.all id) ∧
    charge false (tag p ok) (scan xs) = 2*xs.length ∧
    charge true (tag p ok) (scan xs) = xs.length := by
  induction xs generalizing ok
  · simp [scan,run,charge]
  rename_i b xs ih
  obtain ⟨next,c,e⟩ := single p ok b
  obtain ⟨land,u,v⟩ := ih (ok && b)
  rw [show scan (b::xs) = test b ++ scan xs from rfl,Feedback.append,charge_append,
    charge_append,next,c,e,land,u,v]
  simp [Bool.and_assoc]
  omega

theorem block :
    run (tag p true) (group xs) = state (xs.all id) ∧
    charge false (tag p true) (group xs) + (xs.all id).toNat =
      2*xs.length + 6 + 2*(xs.all id).toNat + edge p (xs.all id) + p.toNat ∧
    charge true (tag p true) (group xs) = xs.length + 4 := by
  obtain ⟨out,c,e⟩ := tested p true xs
  rw [Bool.true_and] at out
  obtain ⟨land,u,v⟩ := collapse p (xs.all id)
  rw [group,Feedback.append,charge_append,charge_append,out,c,e,land,v]
  exact ⟨rfl,by omega,rfl⟩

theorem scanSize : (scan xs).length = 3*xs.length := by
  induction xs
  · rfl
  rename_i b xs ih
  rw [show scan (b::xs) = test b ++ scan xs from rfl,List.length_append,ih,
    show (test b).length = 3 from rfl,List.length_cons]
  omega

theorem dataSize : (data gs).length = 3*tests gs + 18*gs.length := by
  induction gs
  · rfl
  rename_i xs gs ih
  rw [show data (xs::gs) = (arm ++ group xs) ++ data gs from rfl,List.length_append,ih,
    group,List.length_append,List.length_append,scanSize,
    show arm.length = 6 from rfl,show close.length = 12 from rfl]
  simp [tests]
  omega

theorem length : 1 + (packet xs gs).length + 3 = 3*tests (xs::gs) + 18*(gs.length+1) := by
  rw [packet,List.length_append,List.length_append,group,List.length_append,scanSize,dataSize,
    show init.length = 2 from rfl,show close.length = 12 from rfl]
  simp [tests]
  omega

theorem path :
    run (state p) (data gs) = state (last p (results gs)) ∧
    charge false (state p) (data gs) + (last p (results gs)).toNat =
      2*tests gs + 9*gs.length + 2*(results gs).count true + runs p (results gs) + p.toNat ∧
    charge true (state p) (data gs) + (last p (results gs)).toNat =
      tests gs + 5*gs.length + (results gs).count true + p.toNat := by
  induction gs generalizing p
  · simp [data,run,results,tests,runs,last,charge]
  rename_i xs gs ih
  obtain ⟨out,c,e⟩ := again p
  obtain ⟨land,u,v⟩ := block p xs
  obtain ⟨endAt,t,w⟩ := ih (xs.all id)
  rw [show data (xs::gs) = arm ++ (group xs ++ data gs) by
    simp [data],Feedback.append,charge_append,charge_append true,out,c,e,Feedback.append,
    charge_append,charge_append,land,v,endAt]
  simp only [tests,results,List.map_cons,List.sum_cons,last,runs,List.length_cons] at *
  cases a : xs.all id <;> simp [a] at * <;> omega

theorem shorten :
    run first (packet xs gs) = run (state false) (data (xs::gs)) ∧
    charge false first (packet xs gs) + 2 = charge false (state false) (data (xs::gs)) ∧
    charge true first (packet xs gs) = charge true (state false) (data (xs::gs)) := by
  obtain ⟨out,c,e⟩ := again false
  obtain ⟨land,x,y⟩ := start
  simp only [packet,show data (xs::gs) = (arm ++ group xs) ++ data gs from rfl,
    List.append_assoc,Feedback.append,charge_append,out,c,e,land,x,y,Bool.toNat_false,
    true_and,and_true]
  omega

def left (bs : List Bool) :=
  3 + 2*(bs.length-bs.count true) - (runs false bs - (last false bs).toNat)

def right (bs : List Bool) := 1 + (bs.length-bs.count true) + (last false bs).toNat

def budgetC (g s : Nat) := 1 + 2*s + 11*g
def budgetE (g s : Nat) := 1 + s + 6*g

theorem accounting :
    run first (packet xs gs) = state (last false (results (xs::gs))) ∧
    1 ≤ left (results (xs::gs)) ∧ 1 ≤ right (results (xs::gs)) ∧
    charge false first (packet xs gs) + left (results (xs::gs)) =
      budgetC (gs.length+1) (tests (xs::gs)) ∧
    charge true first (packet xs gs) + right (results (xs::gs)) =
      budgetE (gs.length+1) (tests (xs::gs)) := by
  obtain ⟨out,c,e⟩ := path false (xs::gs)
  obtain ⟨land,u,v⟩ := shorten xs gs
  have h := Calendar.bounds false (results (xs::gs))
  have len : (results (xs::gs)).length = gs.length+1 := by simp [results]
  simp only [Bool.toNat_false,List.length_cons] at h c e
  unfold left right budgetC budgetE
  exact ⟨land.trans out,by omega⟩

theorem fits :
    1 + (packet xs gs).length ≤ 65535 ↔ tests (xs::gs) + 6*(gs.length+1) ≤ 21846 := by
  have := length xs gs
  omega

theorem credits {g s : Nat} (fit : s+6*g ≤ 21846) :
    budgetC g s ≤ 65535 ∧ budgetE g s ≤ 65535 := by
  unfold budgetC budgetE
  omega

end Pinwheel.Collective.Feedback.Coverage
