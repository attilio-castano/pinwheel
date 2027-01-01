import Pinwheel.Collective.FlowMove
import Pinwheel.Collective.FlowBatch

/-! One permanent and one conditional hold. A failed renewal erases every
temporary hold at once. The earlier channel can be used to pay for a slot. -/
namespace Pinwheel.Collective.Flow.Screen

open Duplex

variable {ι : Type} {g : List ι} {i : ι}

abbrev Mask (ι : Type) := ι → Bool

def nobody : Mask ι := fun _ => false
def everybody : Mask ι := fun _ => true

/-- An enrolled site is ready unless on temporary hold. -/
def showAt (x l : Mask ι) : Pool ι := fun i =>
  if x i then if l i then .late else .ready else .early

structure Test (ι : Type) where
  fromSet : Mask ι
  target : Mask ι := nobody
  renew : Bool := false
  silent : Mask ι := nobody

variable {x l r a b : Mask ι} {t : Test ι} {w v : List (Test ι)}

def Test.slot (t : Test ι) : Action ι :=
  ⟨fun i => if t.fromSet i then .right else if t.silent i then .silent else .left,
   fun i => ⟨false,t.target i⟩, ⟨true,t.renew⟩⟩

def offer (x l a : Mask ι) : Mask ι := fun i => x i && !l i && a i
def yes (g : List ι) (x l a : Mask ι) := g.any (offer x l a)

def edit (t : Test ι) (l : Mask ι) (z : Bool) : Mask ι :=
  if z then fun i => l i || t.target i else if t.renew then l else nobody

def act (g : List ι) (x l : Mask ι) (t : Test ι) := edit t l (yes g x l t.fromSet)
def walk (g : List ι) (x l : Mask ι) (w : List (Test ι)) := w.foldl (act g x) l

theorem yes_iff : yes g x l a = true ↔ ∃ i ∈ g, x i = true ∧ l i = false ∧ a i = true := by
  simp [yes,offer,and_assoc]

theorem legal : Valid (w.map Test.slot) := by
  intro u m
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
  exact .inl rfl

theorem right : (answers g t.slot (showAt x l)).right = yes g x l t.fromSet := by
  unfold answers yes
  dsimp only
  congr 1
  funext j
  simp only [send,Test.slot,showAt,offer]
  grind [free]

theorem acted : step g t.slot (showAt x l) = showAt x (act g x l t) := by
  funext i
  rw [step,act,←right]
  generalize answers g t.slot (showAt x l) = f
  simp only [showAt,edit,Test.slot]
  by_cases z : f.right = true <;> by_cases q : t.renew = true <;>
    simp [z,q,nobody] <;> grind [advance]

theorem applied : finish g (showAt x l) (w.map Test.slot) = showAt x (walk g x l w) := by
  induction w generalizing l
  · rfl
  rename_i t w ih
  rw [List.map_cons,finish_cons,acted,ih]
  rfl

theorem walk_cons : walk g x l (t::w) = walk g x (act g x l t) w := by
  rfl

theorem walk_append : walk g x l (v++w) = walk g x (walk g x l v) w := by
  simp [walk]

end Pinwheel.Collective.Flow.Screen
