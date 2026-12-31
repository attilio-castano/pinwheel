import Pinwheel.Collective.TimedExecute

/-! A single release names the winning alternative. Count options
from the end, with zero reserved for no acceptable plan. -/
namespace Pinwheel.Collective.Timed

open Classical Skew
variable {a b c : Plan} {word : Line} {g h : Group} {v : Veto}
variable {s t u j i r k l d m q : Nat}
variable {lo base mid hi n w : Nat} {P Q : Prop}

inductive Menu
  | last (item : Formula)
  | first (item : Formula) (rest : Menu)

namespace Menu

def count : Menu → Nat
  | .last _ => 1
  | .first _ rest => rest.count+1

def internal : Menu → Nat
  | .last x => x.width
  | .first x rest => x.width+rest.internal

def guards : Menu → Nat
  | .last x => x.depth+1
  | .first x rest => (if x.width = 0 then 0 else x.depth+1) + rest.guards

def labels : Menu → List Nat
  | .last x => x.labels
  | .first x rest => x.labels ++ rest.labels

noncomputable def score (word : Line) : Menu → Nat
  | .last x => if x.truth word then 1 else 0
  | .first x rest => if x.truth word then rest.count+1 else rest.score word

def top (p : Menu) (base : Nat) := base+p.internal+p.count

def emit : Menu → Nat → Plan
  | .last x, base => x.emit 0 base (base+x.width+1)
  | .first x rest, base =>
    let a := x.emit 0 base ((first x rest).top base)
    let b := rest.emit (base+x.width)
    if x.width = 0 then a.splice b else a.series b

variable {p : Menu}

theorem flat {x : Formula} (empty : x.width = 0) : x.depth = 0 := by
  induction x
  · rfl
  · rw [Formula.width] at empty
    omega
  rename_i x y ix iy
  rw [Formula.width] at empty
  rw [Formula.depth,ix (by omega),iy (by omega),if_pos (by omega)]

theorem nonempty (p : Menu) : 0 < p.count := by
  cases p <;> simp [count]

theorem following (x : Formula) (p : Menu) (base : Nat) :
    (first x p).top base = p.top (base+x.width)+1 := by
  simp only [top,internal,count]
  omega

theorem cost (p : Menu) (base : Nat) :
    (p.emit base).depth+1 = p.guards ∧ (p.emit base).sends.map Veto.owner = p.labels := by
  induction p generalizing base
  · rename_i x
    obtain ⟨d,m⟩ := x.cost 0 base (base+x.width+1)
    exact ⟨congrArg (·+1) d,m⟩
  rename_i x p ih
  let a := x.emit 0 base ((first x p).top base)
  let b := p.emit (base+x.width)
  obtain ⟨da,sa⟩ : a.depth = x.depth ∧ a.sends.map Veto.owner = x.labels :=
    x.cost _ _ _
  obtain ⟨db,sb⟩ : b.depth+1 = p.guards ∧ b.sends.map Veto.owner = p.labels := ih _
  change (if x.width = 0 then a.splice b else a.series b).depth+1 = _ ∧
    (if x.width = 0 then a.splice b else a.series b).sends.map Veto.owner = _
  rw [guards,labels]
  split
  · rename_i simple
    rw [(a.splice_cost b).1,(a.splice_cost b).2,List.map_append,sa,sb,da,flat simple]
    exact ⟨by omega,rfl⟩
  rw [(a.series_cost b).1,(a.series_cost b).2,List.map_append,sa,sb]
  exact ⟨by omega,rfl⟩

end Menu

end Pinwheel.Collective.Timed
