import Pinwheel.Collective.FlowMemory

/-! One group. Sites make at most one offer each and can listen twice.
Roll out an entire program using only three possible conditions per site.
The readout is a separate observer of this transcript. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {u : Action ι} {p : States ι}
  {w v : List (Action ι)}

abbrev Pool (ι : Type) := ι → Hold

def free (x : Hold) := x == .ready

def send (u : Action ι) (s : Pool ι) (i : ι) :=
  if free (s i) then u.offer i else Offer.silent

def answers (g : List ι) (u : Action ι) (s : Pool ι) : Pair :=
  ⟨g.any (fun i => send u s i == .left), g.any (fun i => send u s i == .right)⟩

def step (g : List ι) (u : Action ι) (s : Pool ι) : Pool ι :=
  fun i => advance (s i) (answers g u s) u.keep (u.drop i)

/-- A schedule test independent of who turns up. -/
def Legal (u : Action ι) := u.keep.left = true ∨ ∀ i, u.offer i ≠ .right

def Valid (w : List (Action ι)) := ∀ u ∈ w, Legal u

structure Report (ι : Type) where
  finish : Pool ι
  words : List Pair
  offers : ι → Nat
  holds : ι → Nat

def run (g : List ι) (s : Pool ι) : List (Action ι) → Report ι
  | [] => ⟨s,[],fun _ => 0,fun _ => 0⟩
  | u::w =>
    let next := step g u s
    let t := run g next w
    ⟨t.finish,answers g u s :: t.words,
      fun i => (send u s i != .silent).toNat + t.offers i,
      fun i => (!free (next i)).toNat + t.holds i⟩

def forget (p : States ι) : Pool ι := fun i => hold (p i)

def report (r : Summary ι) : Report ι :=
  ⟨forget r.finish,r.words,r.relayHits,r.detectorHits⟩

variable {s : Pool ι}

theorem project_send : send u (forget p) i = offers u p i := by
  unfold send forget offers state
  cases p i <;> rfl

theorem project_answers : answers g u (forget p) = vote g u p := by
  simp only [answers,project_send,vote]

theorem Legal.ordered (h : Legal u) (g : List ι) (s : Pool ι) :
    Flow.ordered (answers g u s) u.keep = true := by
  rcases h with e|e
  · simp [Flow.ordered,e]
  have t : (answers g u s).right = false := by
    simp [answers,send]
    grind
  simp [Flow.ordered,t]

theorem project_step (h : Legal u) : step g u (forget p) = forget (next g u p) := by
  funext i
  have y := h.ordered g (forget p)
  rw [project_answers] at y
  rw [step,project_answers]
  exact ((ordered_iff _ _ _).mpr y (p i)).symm

theorem project_hold : (!free (forget p i)) = off (p i) := by
  unfold forget
  cases p i <;> rfl

theorem valid_cons : Valid (u::w) ↔ Legal u ∧ Valid w := by
  simp [Valid]

theorem valid_append : Valid (w++v) ↔ Valid w ∧ Valid v := by
  simp [Valid]
  grind

theorem refine (h : Valid w) : run g (forget p) w = report (play g p w) := by
  induction w generalizing p
  · rfl
  rename_i u w ih
  obtain ⟨z,h⟩ := valid_cons.mp h
  rw [run,project_step z,ih h,play]
  simp only [report,project_answers,project_send,project_hold]
  rfl

def append (x y : Report ι) : Report ι :=
  ⟨y.finish,x.words ++ y.words,Inhibit.plus x.offers y.offers,Inhibit.plus x.holds y.holds⟩

theorem compose (x y : List (Action ι)) :
    run g s (x++y) = append (run g s x) (run g (run g s x).finish y) := by
  induction x generalizing s
  · simp [run,append]
    unfold Inhibit.plus
    simp
  rename_i u x ih
  simp [run,ih,append,funext_iff,Inhibit.plus,Nat.add_assoc]

theorem size (g : List ι) (s : Pool ι) (w : List (Action ι)) :
    (run g s w).words.length = w.length := by
  induction w generalizing s <;> simp_all [run]

theorem funded (g : List ι) (s : Pool ι) (w : List (Action ι)) (i : ι) :
    (run g s w).offers i ≤ w.length ∧ (run g s w).holds i ≤ w.length := by
  induction w generalizing s
  · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  rename_i u w ih
  have z := ih (step g u s)
  rw [run,List.length_cons]
  dsimp only
  cases (send u s i != Offer.silent) <;> cases free (step g u s i) <;> simp <;> omega

theorem continuation (h : Valid w) {q : States ι} (e : forget p = forget q) :
    report (play g p w) = report (play g q w) := by
  rw [←refine h,←refine h,e]

end Pinwheel.Collective.Flow
