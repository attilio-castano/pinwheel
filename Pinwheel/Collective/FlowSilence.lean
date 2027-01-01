import Pinwheel.Collective.FlowChoiceTranscript

/-! Turn the first absence of a late objection into a single early vote.
The vote writes local permissions for the selected date. -/
namespace Pinwheel.Collective.Flow.Silence

open Duplex
open Screen (Mask everybody nobody enroll seen)

variable {ι : Type} {g : List ι} {x m f : Mask ι} {p : Hold}

structure Date (ι : Type) where
  enabled : Bool
  object : Mask ι
  retain : Mask ι

variable {d : Date ι} {l : List (Date ι)}

def group (g : List ι) : List (Option ι) := g.map some ++ [none]

def state (x : Mask ι) (p : Hold) : Pool (Option ι)
  | none => p
  | some i => enroll x i

def call (m : Mask ι) (d : Date ι) : Action (Option ι) :=
  ⟨fun i => match i with
    | none => .left
    | some j => if d.object j then .right else .silent,
   fun i => ⟨!(i.elim false m),false⟩,⟨true,!d.enabled⟩⟩

def keep (x m : Mask ι) : Mask ι := fun i => x i && m i

def accepts (g : List ι) (x : Mask ι) (d : Date ι) :=
  d.enabled && !seen g x d.object

def helper (p : Hold) (accept : Bool) : Hold :=
  if p = .late then (if accept then .ready else .late) else .early

theorem request (i : ι) : send (call m d) (state x p) (some i) =
    if x i && d.object i then .right else .silent := by
  cases h : x i <;> simp [send,state,call,enroll,Screen.showAt,nobody,h,free]

theorem echo : send (call m d) (state x p) none =
    if free p then .left else .silent := by
  rfl

theorem answer : answers (group g) (call m d) (state x p) =
    ⟨free p,seen g x d.object⟩ := by
  have v : Screen.offer x nobody d.object = fun i => x i && d.object i := by
    funext i; simp [Screen.offer,nobody]
  have a (b : Bool) : ((if b then Offer.right else .silent) == .left) = false := by cases b <;> rfl
  have b (r : Bool) : ((if r then Offer.right else .silent) == .right) = r := by cases r <;> rfl
  simp only [answers,group,List.any_append,List.any_cons,List.any_map,Function.comp_def,request,echo,a,b,
    seen,Screen.yes,v]
  cases p <;> simp [free]
  all_goals rw [show g.any (fun _ => false) = false by simp] <;> rfl

theorem acts :
    step (group g) (call m d) (state x p) =
      state (if free p then keep x m else x) (helper p (accepts g x d)) := by
  funext j
  rw [step,answer]
  cases j
  · simp only [state,call,helper,accepts,Option.elim_none]
    cases p <;> grind [free,advance]
  rename_i j
  simp only [state,enroll,Screen.showAt,nobody,call,Option.elim_some]
  cases free p <;> cases c : x j <;> cases z : m j <;> simp [advance,keep,c,z]

theorem missed (e : accepts g x d = false) :
    step (group g) (call m d) (state x .late) = state x .late := by
  rw [acts,e]
  rfl

theorem wakes (e : accepts g x d = true) :
    step (group g) (call m d) (state x .late) = state x .ready := by
  rw [acts,e]
  rfl

theorem writes :
    step (group g) (call m d) (state x .ready) = state (keep x m) .early := by
  rw [acts]
  rfl

theorem still :
    step (group g) (call m d) (state x .early) = state x .early := by
  rw [acts]
  rfl

def blank (r : Mask ι) : Date ι := ⟨true,nobody,r⟩

def scan (f : Mask ι) : Mask ι → List (Date ι) → List (Action (Option ι))
  | m, [] => [call m (blank f),call f (blank f)]
  | m, d::l => call m d :: scan f d.retain l

def index (g : List ι) (x : Mask ι) (l : List (Date ι)) := l.findIdx (accepts g x)

def pick (g : List ι) (x f : Mask ι) (l : List (Date ι)) :=
  ((l.find? (accepts g x)).getD (blank f)).retain

theorem open_end : accepts g x (blank f) = true := by
  simp [accepts,blank,←Bool.not_eq_true,Screen.seen_iff,nobody]

theorem chosen : pick g x f (d::l) =
    if accepts g x d then d.retain else pick g x f l := by
  cases e : accepts g x d <;> simp [pick,e]

theorem tick : index g x (d::l) =
    if accepts g x d then 0 else index g x l + 1 := by
  simp [index,List.findIdx_cons]

theorem valid : Valid (scan f m l) := by
  induction l generalizing m
  · simp [Valid,scan,Legal,call]
  rename_i d l ih
  rw [scan,valid_cons]
  exact ⟨.inl rfl,ih⟩

theorem length : (scan f m l).length = l.length+2 := by
  induction l generalizing m
  · rfl
  rename_i d l ih
  rw [scan,List.length_cons,ih,List.length_cons]

end Pinwheel.Collective.Flow.Silence
