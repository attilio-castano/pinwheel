import Pinwheel.Collective.ColorsWire

/-! The parity of a union-preserving word can single out the full set
only at exponential cost. Split flags by whether one new item turns them on. -/
namespace Pinwheel.Collective.Colors

variable {n : Nat} {b : Bool} {x y : SetOf n} {w : Word n}

def empty : SetOf n := fun _ => false

def full : SetOf n := fun _ => true

def hits (w : Word n) (x : SetOf n) := (read w x).count true

def Focus (w : Word n) (c : Nat) := ∀ x,
  (x = full → (hits w x + c)%2 = 1) ∧ (x ≠ full → (hits w x + c)%2 = 0)

theorem full_iff : put b x = full ↔ b = true ∧ x = full := by
  constructor
  · intro h
    exact ⟨congrFun h 0,funext fun i => congrFun h i.succ⟩
  rintro ⟨rfl,rfl⟩
  funext i
  cases i using Fin.cases <;> rfl

theorem expand (y : SetOf (n+1)) :
    y = put (y 0) (fun i => y i.succ) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem headJoin (b c : Bool) (x y : SetOf n) :
    unite (put b x) (put c y) = put (b || c) (unite x y) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem zero_add (x : SetOf n) : unite empty x = x := by
  funext i
  simp [unite,empty]

theorem hit_cons (g : Flag n) (w : Word n) (x : SetOf n) :
    hits (g::w) x = hits w x + (g.val x).toNat := by
  simp [hits,read,List.count_cons]
  cases g.val x <;> rfl

def restrict (g : Flag (n+1)) : Flag n :=
  ⟨fun x => g.val (put false x),fun x y => by
    simpa only [headJoin,Bool.false_or] using g.property (put false x) (put false y)⟩

theorem classify (g : Flag (n+1)) :
    ((restrict g).val empty = false ∧ ∀ x, g.val (put true x) = true) ∨
      ∀ x, g.val (put true x) = (restrict g).val x := by
  have high (x : SetOf n) : g.val (put true x) =
      (g.val (put true empty) || (restrict g).val x) := by
    simpa only [headJoin,Bool.true_or,zero_add,restrict] using
      g.property (put true empty) (put false x)
  cases h : g.val (put true empty)
  · right
    intro x
    simp [high x,h]
  cases b : (restrict g).val empty
  · exact Or.inl ⟨rfl,fun x => by simp [high x,h]⟩
  right
  intro x
  have one := (restrict g).property empty x
  rw [zero_add,b,Bool.true_or] at one
  rw [high x,one,Bool.or_true]

theorem parts (w : Word (n+1)) :
    ∃ a b : Word n, w.length = a.length + b.length ∧ hits a empty = 0 ∧
      ∀ x, hits w (put false x) = hits a x + hits b x ∧
        hits w (put true x) = a.length + hits b x := by
  induction w
  · exact ⟨[],[],rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
  rename_i g w ih
  obtain ⟨a,b,len,e,all⟩ := ih
  rcases classify g with ⟨off,on⟩ | same
  · refine ⟨restrict g :: a,b,by simp [len,Nat.add_right_comm],?_,?_⟩
    · simp [hit_cons,off,e]
    intro x
    simp only [hit_cons,(all x).1,(all x).2,on,List.length_cons,Bool.toNat_true,restrict]
    omega
  refine ⟨a,restrict g :: b,by simp [len,Nat.add_assoc],e,fun x => ?_⟩
  simp [hit_cons,(all x).1,(all x).2,same,restrict,Nat.add_assoc]

end Pinwheel.Collective.Colors
