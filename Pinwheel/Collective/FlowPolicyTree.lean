import Pinwheel.Collective.FlowMeet

/-! Source syntax for the priority compiler. A block has one plus the
given number of jobs. Labels go from left to right, starting at zero. -/
namespace Pinwheel.Collective.Flow.Choice

open Screen (Mask)

inductive Tree where
  | block (extra : Nat)
  | both (left right : Tree)
  | prefer (left right : Tree)

namespace Tree

def width : Tree → Nat
  | .block n => n+1
  | .both p q | .prefer p q => p.width+q.width

def polls : Tree → Nat
  | .block _ => 0
  | .both p q => p.polls+q.polls
  | .prefer p q => p.polls+q.polls+1

def teams : Tree → Nat
  | .block _ => 1
  | .both p q => p.teams*q.teams
  | .prefer p q => p.teams+q.teams

def slots : Tree → Nat
  | .block _ => 0
  | .both p q => p.slots+q.slots
  | .prefer p q => max p.slots q.slots+1

def Site : Tree → Type
  | .block n => Fin (n+1)
  | .both p q | .prefer p q => p.Site ⊕ q.Site

def label : (p : Tree) → p.Site → Nat
  | .block _ => Fin.val
  | .both p q | .prefer p q => Sum.elim p.label (fun j => p.width+q.label j)

theorem nonempty (n : Nat) : List.finRange (n+1) ≠ [] := by
  intro h
  have z := congrArg List.length h
  simp at z

def rule : (p : Tree) → Rule p.Site
  | .block n => Choice.block (List.finRange (n+1)) List.mem_finRange (nonempty n)
  | .both p q => Choice.both p.rule q.rule
  | .prefer p q => Choice.prefer p.rule q.rule

def plan : (p : Tree) → Plan p.rule p.polls p.teams p.slots
  | .block n => leaf (List.finRange (n+1)) List.mem_finRange (nonempty n)
  | .both p q => p.plan.both q.plan
  | .prefer p q => p.plan.prefer q.plan

theorem order (p : Tree) : p.rule.jobs.map p.label = List.range p.width := by
  induction p
  · rename_i n; change (List.finRange (n+1)).map Fin.val = List.range (n+1)
    apply List.ext_getElem <;> simp
  all_goals rename_i p q l r
  all_goals rw [width,List.range_add,←l,←r]
  all_goals simp [Site,rule,Choice.join,group,label,List.map_map,Function.comp_def]

theorem bound (p : Tree) (i : p.Site) : p.label i < p.width := by
  apply List.mem_range.mp
  rw [←order]
  exact List.mem_map_of_mem (p.rule.full i)

theorem unique (p : Tree) : Function.Injective p.label := by
  have h : (p.rule.jobs.map p.label).Nodup := by rw [order]; exact List.nodup_range
  intro i j e
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at h
  let R := fun u v => p.label u = p.label v → u = v
  apply List.Pairwise.forall_of_forall_of_flip (l:=p.rule.jobs) (R:=R) (fun _ _ _ => rfl)
    _ _ (p.rule.full i) (p.rule.full j) e
  · exact h.imp (fun k z => (k z).elim)
  exact h.imp (fun k z => (k z.symm).elim)

def name (p : Tree) (i : p.Site) : Fin p.width := ⟨p.label i,p.bound i⟩

theorem bijection (p : Tree) : Function.Injective p.name ∧ ∀ i, ∃ j, p.name j = i := by
  refine ⟨fun _ _ e => p.unique (congrArg Fin.val e),?_⟩
  intro i
  have h : i.val ∈ p.rule.jobs.map p.label := by rw [order]; exact List.mem_range.mpr i.isLt
  obtain ⟨j,_,e⟩ := List.mem_map.mp h
  exact ⟨j,Fin.ext e⟩

end Tree

end Pinwheel.Collective.Flow.Choice
