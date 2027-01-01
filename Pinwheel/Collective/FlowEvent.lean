import Pinwheel.Collective.FlowParallel

/-! Project a contact into two independent requirements, including chosen read bits. -/
namespace Pinwheel.Collective.Flow.Share

open Duplex Level

variable {ι κ X Y : Type} (fine : Bool) {g k : Pair}

structure Event (ι : Type) where
  before : States ι
  listen : ι → Pair
  votes : Pair
  marks : Pair
  read : Pair

def overlay (f g : Pair) : Pair := ⟨f.left || g.left,f.right || g.right⟩

def Event.a (e : Event ι) := signal e.votes.left e.marks.left
def Event.b (e : Event ι) := signal e.votes.right e.marks.right

def Event.hits (e : Event ι) (i : ι) := effect fine (e.before i) (e.listen i)

def Event.stay (e : Event ι) (x y : Level) :=
  ∀ i, e.hits fine i x y = e.hits fine i e.a e.b

def Event.left (e : Event ι) : Row :=
  ⟨e.votes.left,fun z => (e.read.left → z ≠ answer) ∧ e.stay fine z e.b⟩

def Event.right (e : Event ι) : Row :=
  ⟨e.votes.right,fun z => (e.read.right → z ≠ answer) ∧ e.stay fine e.a z⟩

def Reads (v f r : Pair) :=
  (r.left → v.left = f.left) ∧ (r.right → v.right = f.right)

def Event.safe (e : Event ι) (g k : Pair) :=
  let f := overlay e.votes g
  Reads f e.votes e.read ∧
  ∀ i, project fine (update (e.before i) f k (e.listen i)) =
       project fine (update (e.before i) e.votes e.marks (e.listen i))

variable {e : Event ι}

theorem same (e : Event ι) {x y : Level} :
    e.stay fine x y ↔ e.stay fine x e.b ∧ e.stay fine e.a y := by
  simp only [Event.stay,Event.hits,rectangle (a:=e.a) (b:=e.b) (x:=x) (y:=y),forall_and]

theorem left (e : Event ι) :
    (e.left fine).safe g.left k.left ↔
    (e.read.left → (overlay e.votes g).left = e.votes.left) ∧
    e.stay fine (signal (overlay e.votes g).left k.left) e.b := by
  unfold Row.safe Event.left overlay
  simp only
  cases h : e.votes.left
  · cases k.left <;> simp [signal]
  simp [Event.stay,Event.a,h,signal]

theorem right (e : Event ι) :
    (e.right fine).safe g.right k.right ↔
    (e.read.right → (overlay e.votes g).right = e.votes.right) ∧
    e.stay fine e.a (signal (overlay e.votes g).right k.right) := by
  unfold Row.safe Event.right overlay
  simp only
  cases h : e.votes.right
  · cases k.right <;> simp [signal]
  simp [Event.stay,Event.b,h,signal]

theorem split_event : e.safe fine g k ↔
    (e.left fine).safe g.left k.left ∧ (e.right fine).safe g.right k.right := by
  rw [left,right]
  unfold Event.safe Reads
  simp only [← physical]
  rw [←and_and_and_comm]
  exact and_congr_right fun _ => same fine e

theorem left_sound [Nonempty X] (u : X → Event ι) {m : Bool}
    (h : ∀ x, (u x).marks.left = m) :
    Sound (expose fun x => (u x).left fine) := by
  constructor
  · apply good (k:=m)
    intro x
    have a : (u x).safe fine empty (u x).marks := by
      simp [Event.safe,overlay,Reads,empty]
    rw [←h x]
    exact ((split_event fine).mp a).1
  intro h₀ h₂ x e
  refine ⟨by simp,?_⟩
  intro i
  exact left_interval ((h₀ x e).2 i) ((h₂ x e).2 i)

theorem right_sound [Nonempty X] (u : X → Event ι) {m : Bool}
    (h : ∀ x, (u x).marks.right = m) :
    Sound (expose fun x => (u x).right fine) := by
  constructor
  · apply good (k:=m)
    intro x
    have a : (u x).safe fine empty (u x).marks := by
      simp [Event.safe,overlay,Reads,empty]
    rw [←h x]
    exact ((split_event fine).mp a).2
  intro h₀ h₂ x e
  refine ⟨by simp,?_⟩
  intro i
  exact right_interval ((h₀ x e).2 i) ((h₂ x e).2 i)

def Test (u : X → Event ι) (v : Y → Event κ) (k : Pair) : Prop :=
  Fits (expose fun x => (u x).left fine) (expose fun y => (v y).left fine) k.left ∧
  Fits (expose fun x => (u x).right fine) (expose fun y => (v y).right fine) k.right

theorem exact_test {u : X → Event ι} {v : Y → Event κ} :
    Test fine u v k ↔ ∀ x y, (u x).safe fine (v y).votes k ∧ (v y).safe fine (u x).votes k := by
  simp only [Test,fits,split_event,Event.left,Event.right]
  grind

end Pinwheel.Collective.Flow.Share
