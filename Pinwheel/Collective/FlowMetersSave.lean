import Pinwheel.Collective.FlowMetersScore

/-! One job uses two separate masks. Both sums count the same duplicates everywhere else. -/
namespace Pinwheel.Collective.Flow.Counters

open Duplex
open Cover (yesA yesB exclusive)

variable {ι α : Type} {g : List ι} {p q : States ι} {i : ι}
    {s t : Phase} {a b : Pair} {w v : List Pair}
variable {j : Test ι α} {l : List (Test ι α)}
variable [DecidableEq ι] {k : α}

def extra : Test ι Bool := ⟨fun k => if k then yesB else yesA,fun _ => empty⟩

def monitor [DecidableEq ι] (g : List ι) : List (Test ι α) :=
  g.map fun i => ⟨fun _ => full,(Cover.station i).listen⟩

def oneLess [DecidableEq ι] (g : List ι) := extra :: monitor g

theorem monitor_test (k : α) (n : g.Nodup) (e : w.length = g.length) :
    alone w ↔ observe k (monitor g) w = 0 ∧
      ∀ i ∈ g, Cover.spent (parts k (monitor g) w) i = true := by
  have d : w.length = (monitor (α:=α) g).length := by simp [monitor,e]
  have p : (parts k (monitor g) w).map Prod.fst = Cover.words g := by
    rw [frame_shape d]
    simp [monitor,asJob,Cover.words,Cover.station,Function.comp_def]
  rw [←frame_alone (k:=k) d,←Cover.correct n p,Cover.observed,frame_charge]

theorem one (n : g.Nodup) : Solves g cold (monitor (α:=Unit) g) := by
  intro w v e f y z x
  simp only [monitor,List.length_map] at e f
  obtain ⟨a,b⟩ := (monitor_test () n e).mp x
  exact (monitor_test () n f).mpr ⟨(y ()).symm.trans a,fun i m =>
    (same_ready z m).symm.trans (b i m)⟩

theorem duplicated :
    observe false (monitor g) w = observe true (monitor g) w := by
  induction g generalizing w <;> cases w <;> simp_all [monitor,observe]

omit [DecidableEq ι] in
theorem after_extra {l : List (Test ι Bool)} (h : Same g cold (extra::l) (a::w) (b::v)) :
    Same g cold l w v := by
  intro i m
  have z := h i m
  rw [Cover.Same,records,records,Cover.cons,Cover.cons,Cover.price,Cover.price] at z
  simp [Cover.advance,extra,row,cold,update,empty,off] at z
  exact z

theorem test (n : g.Nodup) (e : w.length = g.length) :
    alone (a::w) ↔
      observe false (oneLess g) (a::w) + observe true (oneLess g) (a::w) = 1 ∧
      ∀ i ∈ g, Cover.spent (parts true (monitor g) w) i = true := by
  rw [alone_cons,monitor_test true n e,oneLess,observe,observe,duplicated]
  rcases a with ⟨x,y⟩
  cases x <;> cases y <;> simp [extra,exclusive,meets,yesA,yesB] <;> omega

theorem enough (n : g.Nodup) : Solves g cold (oneLess g) := by
  intro w v e f y z x
  cases w <;> cases v <;> simp [oneLess,monitor] at e f
  rename_i a w b v
  obtain ⟨k,m⟩ := (test n e).mp x
  rw [y false,y true] at k
  exact (test n f).mpr ⟨k,fun i t => (same_ready (after_extra z) t).symm.trans (m i t)⟩

end Pinwheel.Collective.Flow.Counters
