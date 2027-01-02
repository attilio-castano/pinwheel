import Pinwheel.Collective.FlowRelabel
import Pinwheel.Collective.FlowProgramTable

/-! A verified way to run the reference compiler. Cache the endpoint of
a merge when it is determined. Force each register label to a vector
before using it as the destination of a later edit. -/
namespace Pinwheel.Collective.Flow.Labels

open InPlace Hub Colors Screen

variable {α : Type} [DecidableEq α]

def doneAt (z y : α) (f : α → α) (x : α) :=
  if x = z ∨ x = y then x else f x

def next (z : α) (b : Bool) (f : α → α) (l : List α) : Option (Successor α) :=
  let y := f z
  if y = z then
    match l with
    | [] => none
    | a::t =>
      if f a = a ∨ (b = true ∧ f a = z) then
        some ⟨[],f,t⟩
      else
        some ⟨[⟨a,false⟩],f ∘ swap z a,if b then t else l⟩
  else if y ∈ l then
    some ⟨[⟨y,false⟩],f ∘ swap z y,l.erase y⟩
  else
    some ⟨[⟨y,true⟩],doneAt z y f,l⟩

def trace (z : α) (b : Bool) : Nat → (α → α) → List α → List (Step α)
  | 0, _, _ => []
  | n+1, f, l =>
    match next z b f l with
    | none => []
    | some p => p.op ++ trace z b n p.state.target p.state.left

def plan (z : α) (l : List α) (f : α → α) : List (Step α) :=
  let t := l.erase z
  let cap := 2*t.length+1
  match hole l f with
  | none => trace z false cap f t
  | some y => trace z true cap (swap z y ∘ f) t ++ [⟨y,false⟩]

theorem next_eq : next (α:=α) = Hub.next := by
  rfl

theorem trace_eq (z : α) (b : Bool) (k : Nat) (f : α → α) (l : List α) :
    trace z b k f l = Hub.trace z b k f l := by
  induction k generalizing f l
  · rfl
  rename_i k ih
  rw [trace,Hub.trace,next_eq]
  cases Hub.next z b f l <;> simp [ih]

theorem plan_eq (z : α) (l : List α) (f : α → α) :
    plan z l f = Hub.plan z l f := by
  unfold plan Hub.plan
  cases hole l f <;> simp [trace_eq]

variable {n : Nat}

def pack (x : SetOf n) := Vector.ofFn x
def unpack (v : Vector Bool n) : SetOf n := v.get

def denot (f : SetOf n → SetOf n) (v : Vector Bool n) := pack (f (unpack v))

def edits (f : SetOf n → SetOf n) :=
  (InPlace.reduce (denot f) ((rows n).map pack)).map (Relabel.edit unpack)

def steps (f : SetOf n → SetOf n) :=
  (plan (pack nobody) ((rows n).map pack) (denot f)).map (Relabel.step unpack)

def compile {C : Type} (lower : Step (SetOf n) → List C) (f : SetOf n → SetOf n) :=
  (steps f).flatMap lower

variable {f : SetOf n → SetOf n}

local instance instLabelsEq : DecidableEq (SetOf n) := InPlace.equal

theorem restore (x : SetOf n) : unpack (pack x) = x := by
  funext i
  simp [pack,unpack,Vector.get]
  rfl

theorem injective : Function.Injective (pack (n:=n)) := by
  intro x y h
  simpa [restore] using congrArg unpack h

theorem commute : Relabel.Link pack f (denot f) := by
  intro x
  simp [denot,restore]

theorem edits_eq : edits f = InPlace.edits f := by
  rw [edits,commute.eliminate injective,List.map_map,InPlace.edits]
  conv => rhs; rw [←List.map_id (InPlace.reduce f (rows n))]
  rw [List.map_inj_left]
  intro a _
  simp [Relabel.edit,restore]

theorem steps_eq : steps f = Hub.plan nobody (rows n) f := by
  rw [steps,plan_eq,commute.walk injective,List.map_map]
  conv => rhs; rw [←List.map_id (Hub.plan nobody (rows n) f)]
  rw [List.map_inj_left]
  intro a _
  simp [Relabel.step,restore]

theorem compile_eq {C : Type} (lower : Step (SetOf n) → List C) :
    compile lower f = Hub.compile lower f := by
  rw [compile,steps_eq,Hub.compile]

end Pinwheel.Collective.Flow.Labels
