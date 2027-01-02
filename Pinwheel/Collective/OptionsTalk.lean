import Pinwheel.Collective.FormulaOptions
import Pinwheel.Collective.OptionsPrefix

/-! A binary conversation for an arbitrary result. Each side
may use its own private input in the final decoder. -/
namespace Pinwheel.Collective.Options

open Classical Conversation Crossing

variable {A M R : Type} {d k n m : Nat} {speaker s : Bool}
variable {x y : A}

inductive Talk (A R : Type)
  | endAt (left right : A → R)
  | ask (left : Bool) (bit : A → Bool) (lo hi : Talk A R)

namespace Talk

def run : Talk A R → A → A → R × R
  | .endAt f g, a, b => (f a,g b)
  | .ask left bit lo hi, a, b => if bit (if left then a else b) then hi.run a b else lo.run a b

def depth : Talk A R → Nat
  | .endAt .. => 0
  | .ask _ _ l r => max l.depth r.depth + 1

def correct (s : Bool) (f : A → A → R) (t : Talk A R) :=
  ∀ a b, (t.run a b).1 = f a b ∧ (s → (t.run a b).2 = f a b)

def project (f : R → Bool) : Talk A R → Tree A A
  | .endAt l _ => .finish (fun x => f (l x))
  | .ask true bit l r => .ask bit (l.project f) (r.project f)
  | .ask false bit l r => .reply bit (l.project f) (r.project f)

variable {t : Talk A R} {p q : A → Prop} {f : A → A → R}

theorem budget (g : R → Bool) (t : Talk A R) : (t.project g).depth = t.depth := by
  induction t
  · rfl
  rename_i side bit l r ih jh
  cases side <;> simp [project,Tree.depth,depth,ih,jh]

theorem first (g : R → Bool) (t : Talk A R) (x y : A) :
    (t.project g).read y x = g (t.run x y).1 := by
  induction t
  · rfl
  rename_i side bit l r ih jh
  cases side <;> simp [project,Tree.read,run,ih,jh] <;> split <;> rfl

theorem second (g : R → Bool)
    (ok : ∀ x y, p x → q y → (t.run x y).1 = (t.run x y).2) : Also (t.project g) p q := by
  induction t generalizing p q
  · rename_i l r
    exact ⟨fun y => g (r y),fun a b i j => congrArg g (ok a b i j)⟩
  rename_i side bit l r ih jh
  cases side
  · refine ⟨ih ?_,jh ?_⟩
    · rintro x y px ⟨qy,eq⟩; simpa [run,eq] using ok x y px qy
    rintro x y px ⟨qy,eq⟩; simpa [run,eq] using ok x y px qy
  refine ⟨ih ?_,jh ?_⟩
  · rintro x y ⟨px,eq⟩ qy; simpa [run,eq] using ok x y px qy
  rintro x y ⟨px,eq⟩ qy; simpa [run,eq] using ok x y px qy

theorem reduce (ok : correct s f t) (g : R → Bool) :
    Formula.Solves (fun a b => g (f a b)) (project g t) ∧ (s → Both (project g t)) := by
  constructor
  · intro y x; rw [first,(ok x y).1]
  intro yes
  exact second g (fun x y _ _ => (ok x y).1.trans ((ok x y).2 yes).symm)

end Talk

end Pinwheel.Collective.Options
