import Pinwheel.Collective.FlowBank

/-! Two sites per bit. Both run the same table. Each selected zero
generates the echo, without asking a host to copy or negate a bit. -/
namespace Pinwheel.Collective.Flow.Logic

open Duplex Chorus

variable {α : Type} {l : List α} {d : Bool} {u : Update α} {x : α → Bool}

def twins (l : List α) := l.map (Prod.mk false) ++ l.map (Prod.mk true)

def duplicate (x : α → Bool) : Bool × α → Bool := fun j => x j.2

def twinRule (u : Update α) : Rule (Bool × α) :=
  ⟨u.short,fun j => u.table j.2,
    fun j => if u.source j.2 then (if j.1 then .right else .left) else .silent⟩

def paired : Layout α (Bool × α) :=
  ⟨true,twins,duplicate,fun d u => action d (twinRule u),Prod.mk false⟩

theorem twin_echo :
    Echoes (twins l) (twinRule u) (duplicate x) (trigger true l x u) := by
  simp [Echoes,join,twins,contributors,duplicate,twinRule,paid,trigger,Function.comp_def]
  constructor <;> apply Bool.eq_iff_iff.mpr <;> simp <;> grind

theorem twin_size : (paired.ports l d).length = 2*l.length + 1 + d.toNat := by
  cases d <;> simp [Layout.ports,group,paired,twins,pilots] <;> omega

theorem paired_ok : Implements (paired (α:=α)) := by
  constructor
  · intro l i m; exact List.mem_append_left _ (List.mem_map.mpr ⟨i,m,rfl⟩)
  · intro x i; rfl
  · intro d u h l x
    have k : sound d (twinRule u) := ⟨h.1,fun j => h.2 j.2⟩
    exact execute k twin_echo
  intro d u h
  exact clock (double:=d) (r:=twinRule u)

end Pinwheel.Collective.Flow.Logic
