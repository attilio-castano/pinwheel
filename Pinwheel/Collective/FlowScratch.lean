import Pinwheel.Collective.FlowBank

/-! Two scratch sites for the whole register. Both listen once to get the
inverse of the OR. The common program consumes that answer then resets them. -/
namespace Pinwheel.Collective.Flow.Logic

open Duplex Chorus

variable {α : Type} {l : List α} {d : Bool} {u : Update α} {x : α → Bool}

def extra (l : List α) := l.map Sum.inl ++ [.inr false,.inr true]

def temp (x : α → Bool) (v : Bool) : α ⊕ Bool → Bool := Sum.elim x (fun _ => v)

def request (u : Update α) : Vote (Port (α ⊕ Bool)) :=
  ⟨fun | .bit (.inl i) => u.source i | _ => false,
   fun | .bit (.inr _) => true | _ => false⟩

def gather (u : Update α) := issue false false (request u)

def scratchRule (u : Update α) : Rule (α ⊕ Bool) :=
  ⟨u.short,Sum.elim u.table (fun _ => 15),
    Sum.elim (fun _ => .silent) (fun b => if b then .right else .left)⟩

def scratch : Layout α (α ⊕ Bool) :=
  ⟨false,extra,fun x => temp x true,fun d u => gather u :: action d (scratchRule u),Sum.inl⟩

theorem signal :
    any (group (extra l) d) (box (temp x true)) (request u).speakers = trigger false l x u := by
  have ready (v : Bool) : free (bitState v) = v := by cases v <;> rfl
  cases d <;> simp [any,group,pilots,extra,request,trigger,box,temp,ready,Function.comp_def]

theorem prepare :
    Moves (group (extra l) d) (box (temp x true)) [gather u]
      (box (temp x (!trigger false l x u))) := by
  apply ordered_move (valid_cons.mpr ⟨.inl rfl,by simp [Valid]⟩)
  funext i
  simp only [finish,run,gather,Flow.change,signal]
  cases i with
  | pilot _ => simp [request,Flow.effect,box]
  | bit i => cases i with
    | inl j => simp [request,Flow.effect,box,temp]
    | inr b => cases trigger false l x u <;> rfl

theorem scratch_echo {c : Bool} :
    Echoes (extra l) (scratchRule u) (temp x (!c)) c := by
  cases c <;> simp [Echoes,extra,join,contributors,scratchRule,temp,paid,Function.comp_def]
  grind

theorem scratch_allowed (h : allowed d u) : sound d (scratchRule u) := by
  refine ⟨h.1,?_⟩
  rintro (i|b)
  · exact h.2 i
  change legal u.short (15 : Table) = true
  cases u.short <;> rfl

theorem scratch_change (c : Bool) :
    change (scratchRule u) (temp x (!c)) c = temp (fun i => eval (u.table i) (x i) c) true := by
  funext i
  rcases i with i|b
  · rfl
  change eval 15 (!c) c = true
  cases c <;> decide +kernel

theorem scratch_size : (scratch.ports l d).length = l.length + 3 + d.toNat := by
  cases d <;> simp [Layout.ports,group,scratch,extra,pilots] <;> omega

theorem scratch_ok : Implements (scratch (α:=α)) := by
  constructor
  · intro l i m; exact List.mem_append_left _ (List.mem_map.mpr ⟨i,m,rfl⟩)
  · intro x i; rfl
  · intro d u h l x
    have k := execute (scratch_allowed h)
      (scratch_echo (l:=l) (x:=x) (c:=trigger false l x u))
    rw [scratch_change] at k
    exact prepare.trans k
  intro d u h
  exact congrArg Nat.succ (clock (double:=d) (r:=scratchRule u))

end Pinwheel.Collective.Flow.Logic
