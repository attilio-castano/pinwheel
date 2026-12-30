import Pinwheel.Collective.TransitLink

/-! The rotations have just a public leader. The first owner
and the remaining owners independently program the two bridges. -/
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

namespace Link

def privatePart (c : Control I) : Link m n I → Prop
  | .a _ | .b _ => True
  | .ab i => c.ab i
  | .ba i => c.ba i

def Lead (lane : Link m n I → Lane bus) (p : List (Control I)) :=
  ∀ j c, p[j]? = some c → ∀ e, (lane e).leader.offer j ↔ select c e

def Join (lane : Link m n I → Lane bus) (q : List (Control I)) :=
  ∀ j c, q[j]? = some c → ∀ e, permission (lane e).others j ↔ privatePart c e

variable {p q w : List (Control I)} {u v : Control I}
    {lane : Link m n I → Lane bus}

theorem rotation (valid : Load w p) (found : p[j]? = some u) :
    ∃ c, w[j]? = some c ∧ u.a = c.a ∧ u.b = c.b := by
  have same := congrArg (fun z => z[j]?) valid
  simp only [List.getElem?_zipWith,List.getElem?_map,found,Option.map_some] at same
  cases h : w[j]? <;> rw [h] at same <;> simp at same
  exact ⟨_,rfl,by rw [← same]; exact ⟨rfl,rfl⟩⟩

theorem agree (pFit : Load w p) (qFit : Load w q)
    (a : p[j]? = some u) (b : q[j]? = some v) : u.a = v.a ∧ u.b = v.b := by
  obtain ⟨c,one,ea,eb⟩ := rotation pFit a
  obtain ⟨d,two,fa,fb⟩ := rotation qFit b
  have eq := Option.some.inj (one.symm.trans two); subst d
  exact ⟨ea.trans fa.symm,eb.trans fb.symm⟩

theorem Lead.drives (first : Lead lane p) (other : Join lane q)
    (pFit : Load w p) (qFit : Load w q) :
    Drives lane 0 (List.zipWith Control.meet p q) := by
  intro j c found e; rw [Nat.zero_add,Lane.allow,Bool.and_eq_true]
  rw [List.getElem?_zipWith] at found
  cases lp : p[j]? <;> cases rq : q[j]? <;> simp [lp,rq] at found
  subst c; obtain ⟨ea,eb⟩ := agree pFit qFit lp rq
  rw [first _ _ lp,other _ _ rq]
  cases e <;> simp [select,privatePart,Control.meet,ea,eb]

theorem Lead.exec (first : Lead lane p) (other : Join lane q)
    (pFit : Load w p) (qFit : Load w q) (a : p.length = k) (b : q.length = k)
    (g : Layout m n I) :
    rails g (trace lane (source g) initial k) = g.exec (Layout.start m n) p q := by
  have same := run (first.drives other pFit qFit) (trace lane (source g) initial) (fun _ => rfl)
  have init : trace lane (source g) initial 0 = initial := rfl
  rw [init,start,List.length_zipWith,a,b,Nat.min_self,Nat.zero_add] at same; exact same

end Link

end Pinwheel.Collective.Transit
