import Pinwheel.Collective.FlowRowProof

/-! A star of exchanges around z. The desired output label for the
occupants of i is f i. When vacant is true, no real output wants z,
so f i = z denotes an unoccupied label. -/
namespace Pinwheel.Collective.Flow.Hub

open InPlace

variable {α : Type} [DecidableEq α] {z a b x : α} {l : List α}
  {f : α → α} {vacant : Bool} {fuel : Nat}

structure Step (α : Type) where
  to : α
  merge : Bool

def act (z x : α) (step : Step α) := edit x ⟨z,step.to,step.merge⟩

def supply (z : α) (vacant : Bool) (f : α → α) (l : List α) :=
  2*l.length + (if vacant then (if f z = z then 0 else 1) else (if f z = z then 1 else 0))

structure State (α : Type) where
  target : α → α
  left : List α

structure Successor (α : Type) where
  op : List (Step α)
  state : State α

def fixBoth (z : α) (f : α → α) (x : α) := if x = z ∨ x = f z then x else f x

def next (z : α) (vacant : Bool) (f : α → α) (l : List α) : Option (Successor α) :=
  if f z = z then
    match l with
    | [] => none
    | a::t =>
      if f a = a ∨ (vacant = true ∧ f a = z) then
        some ⟨[],f,t⟩
      else
        some ⟨[⟨a,false⟩],f ∘ swap z a,if vacant then t else l⟩
  else if f z ∈ l then
    some ⟨[⟨f z,false⟩],f ∘ swap z (f z),l.erase (f z)⟩
  else
    some ⟨[⟨f z,true⟩],fixBoth z f,l⟩

def trace (z : α) (vacant : Bool) : Nat → (α → α) → List α → List (Step α)
  | 0, _, _ => []
  | n+1, f, l =>
    match next z vacant f l with
    | none => []
    | some p => p.op ++ trace z vacant n p.state.target p.state.left

structure Good (z : α) (vacant : Bool) (f : α → α) (l : List α) : Prop where
  distinct : z ∉ l
  injective : vacant = false → Function.Injective f
  outside : ∀ i, i ≠ z → i ∉ l → f i = i ∨ (vacant = true ∧ f i = z)

theorem one_step {p : Successor α} (q : next z vacant f l = some p) : p.op.length ≤ 1 := by
  unfold next at q
  split at q
  · cases l <;> simp at q
    split at q <;> simp at q <;> subst p <;> simp
  split at q <;> simp at q <;> subst p <;> simp

theorem bound : (trace z vacant fuel f l).length ≤ fuel := by
  induction fuel generalizing f l
  · exact Nat.zero_le _
  rename_i n ih
  rw [trace]
  cases v : next z vacant f l
  · exact Nat.zero_le _
  rename_i p
  have e := one_step v
  have k := ih (f:=p.state.target) (l:=p.state.left)
  simp only [List.length_append]
  omega

theorem transport (h : Good z vacant f l) :
    vacant = false → Function.Injective (f ∘ swap z a) := by
  intro v i j k
  have u := congrArg (swap z a) (h.injective v k)
  rwa [inverse,inverse] at u

end Pinwheel.Collective.Flow.Hub
