import Pinwheel.Collective.TransitRead
import Pinwheel.Collective.MeetingPayload

/-! Compile a stationary layout into four families of transitions.
Index rotations by their destinations and bridges by tap. -/
namespace Pinwheel.Collective.Transit

open Program.StreamingReady Pipeline
open Feedback.Drain (Fell)
open Remoteness (Bits)
open Alignment (Provider Duplex pin strobe)
open Feedback.PairClock (pack)
open Strobe

variable {V E : Type} {bus t f i j n k m : Nat}
open Classical

open Meeting Crossing
open Crossing.Layers

variable {I : Type} {g : Layout m n I} {h d : Nat}

inductive Link (m n : Nat) (I : Type) where
  | a (u : Fin m)
  | b (v : Fin n)
  | ab (k : I)
  | ba (k : I)

namespace Link

def intoA (g : Layout m n I) (u : Fin m) : Link m n I → Prop
  | .a w => w = u
  | .ba i => g.a i = addr 1 u
  | _ => False

def intoB (g : Layout m n I) (v : Fin n) : Link m n I → Prop
  | .b w => w = v
  | .ab i => g.b i = addr 1 v
  | _ => False

def source (g : Layout m n I) : Link m n I → Link m n I → Prop
  | .a u => intoA g (addr 1 u)
  | .b v => intoB g (addr 1 v)
  | .ab k => intoA g (g.a k)
  | .ba k => intoB g (g.b k)

def select (c : Control I) : Link m n I → Prop
  | .a _ => c.a
  | .b _ => c.b
  | .ab i => c.ab i
  | .ba i => c.ba i

def initial : Bits (Link m n I)
  | .a _ => true
  | _ => false

def rails (g : Layout m n I) (x : Bits (Link m n I)) : Rail m n :=
  ⟨fun u => ∃ e, intoA g u e ∧ x e,fun v => ∃ e, intoB g v e ∧ x e⟩

variable {x : Bits (Link m n I)} {lane : Link m n I → Lane bus}

theorem any (p : Link m n I → Prop) :
    (∃ e, p e) ↔ (∃ i, p (.a i)) ∨ (∃ i, p (.b i)) ∨ (∃ k, p (.ab k)) ∨ ∃ k, p (.ba k) := by
  constructor
  · rintro ⟨e,h⟩; cases e <;> grind
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,h⟩) <;> exact ⟨_,h⟩

theorem start (g : Layout m n I) : rails g initial = Layout.start m n := by
  simp [rails,any,intoA,intoB,initial,Layout.start]

theorem active (g : Layout m n I) (x : Bits (Link m n I)) :
    lit (fun _ => True) x ↔ Layout.answer (rails g x) := by
  simp only [lit,decide_eq_true_eq,true_and,Layout.answer,rails]
  constructor
  · rintro ⟨e,l⟩; cases e with
    | a i => exact Or.inl ⟨i,.a i,rfl,l⟩
    | b i => exact Or.inr ⟨i,.b i,rfl,l⟩
    | ab k => exact Or.inr ⟨back (g.b k),.ab k,(Layout.forward _).symm,l⟩
    | ba k => exact Or.inl ⟨back (g.a k),.ba k,(Layout.forward _).symm,l⟩
  rintro (⟨_,e,_,hit⟩|⟨_,e,_,hit⟩) <;> exact ⟨e,hit⟩

theorem tick (g : Layout m n I) (x : Bits (Link m n I)) {c : Control I}
    (program : ∀ e, (lane e).allow j ↔ select c e) :
    rails g (step lane (source g) j x) = g.step (rails g x) c := by
  simp [rails,step,Layout.step,any,lit,program,source,intoA,intoB,select,and_comm]

def Drives (lane : Link m n I → Lane bus) (f : Nat) (w : List (Control I)) :=
  ∀ j c, w[j]? = some c → ∀ e, (lane e).allow (f+j) ↔ select c e

theorem run {w : List (Control I)} (ok : Drives lane f w)
    (x : Nat → Bits (Link m n I)) (next : ∀ i, x (i+1) = step lane (source g) i (x i)) :
    rails g (x (f+w.length)) = w.foldl g.step (rails g (x f)) := by
  induction w generalizing f
  · rfl
  rename_i c w ih; rw [List.length_cons,List.foldl_cons]
  have rule := tick g (x f) (j := f+0) (c := c) (lane := lane) (ok 0 c rfl)
  have rule' : rails g (x (f+1)) = g.step (rails g (x f)) c := by rw [next]; exact rule
  rw [← rule',show f+(w.length+1) = f+1+w.length by omega]
  apply ih; intro j v found e
  rw [show f+1+j = f+(j+1) by omega]; exact ok (j+1) v (by simpa) e

end Link

end Pinwheel.Collective.Transit
