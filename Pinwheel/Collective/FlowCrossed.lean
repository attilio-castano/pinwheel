import Pinwheel.Collective.FlowTrioTable

/-! Two-site obstruction. With mandatory expiry, opposite singleton
holds on the same side cannot emerge from an uncrossed pair. -/
namespace Pinwheel.Collective.Flow.Basis

open Duplex Screen

variable {u : Core.Op Bool} {w : List (Core.Op Bool)} {s z : Pool Bool}
  {i : Bool} {x : Mask Bool} {h : Hold}

def sites := [false,true]

def atSide (h : Hold) (s z : Pool Bool) :=
  s false ≠ h ∧ s true = h ∧ z false = h ∧ z true ≠ h

def crossed (s z : Pool Bool) := atSide .early s z ∨ atSide .late z s

def side (u : Core.Op Bool) := mark u.late

theorem passive (n : h ≠ .ready) (a : h ≠ side u) :
    step sites u.emit s i = h ↔ s i = h := by
  rw [step]
  generalize answers sites _ _ = v
  unfold side mark at a
  cases t : u.late <;> cases s i <;> cases h <;>
    simp_all [Core.Op.emit,issue,advance] <;> grind

theorem on_side (k : u.keep = false) :
    step sites u.emit s i = side u ↔
    any sites s u.speakers = true ∧ (s i = side u ∨ s i = .ready ∧ u.listeners i = true) := by
  rw [step]
  cases t : u.late
  · have e : (answers sites u.emit s).left = any sites s u.speakers := by
      rcases u with ⟨_,_,r,d⟩; simp at t; subst_vars
      exact early_vote (v:=⟨r,d⟩) (pay:=false)
    generalize answers sites _ _ = v at *
    cases s i <;> simp [side,mark,Core.Op.emit,issue,advance,t,k] <;> grind
  have e : (answers sites u.emit s).right = any sites s u.speakers := by
    rcases u with ⟨_,_,r,d⟩; simp at t; subst_vars
    exact late_vote (v:=⟨r,d⟩) (pay:=false)
  generalize answers sites _ _ = v at *
  cases s i <;> simp [side,mark,Core.Op.emit,issue,advance,t,k] <;> grind

theorem has_ready {q : Mask Bool} (m : any sites s q = true) :
    s false = .ready ∨ s true = .ready := by
  obtain ⟨i,_,e,_⟩ := any_iff.mp m
  cases i <;> simp [e]

theorem before (k : u.keep = false) (n : h ≠ .ready)
    (a : atSide h (step sites u.emit s) (step sites u.emit z)) :
    atSide h s z ∨ (h = .early ∧ atSide .late z s) ∨ (h = .late ∧ atSide .early z s) := by
  by_cases e : h = side u
  · subst h
    simp only [atSide,Ne,on_side k] at a
    have f := has_ready a.2.1.1
    have t := has_ready a.2.2.1.1
    generalize side u = l at *
    cases l <;> cases h₁ : s false <;> cases h₂ : z true <;> grind [atSide]
  exact .inl (by simpa only [atSide,Ne,passive n e] using a)

theorem earlier (k : u.keep = false) (v : crossed (step sites u.emit s) (step sites u.emit z)) :
    crossed s z := by
  rcases v with a|b
  · have m := before k (by decide) a
    grind [crossed]
  have m := before k (by decide) b
  grind [crossed]

theorem mandatory (k : ∀ u ∈ w, u.keep = false)
    (m : crossed (Core.run sites s w) (Core.run sites z w)) : crossed s z := by
  induction w generalizing s z
  · exact m
  rename_i u w ih
  exact earlier (k u List.mem_cons_self) (ih (fun v j => k v (List.mem_cons_of_mem _ j)) m)

end Pinwheel.Collective.Flow.Basis
