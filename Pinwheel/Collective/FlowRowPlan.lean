import Pinwheel.Collective.FlowTwoRoles

/-! A compiler for any instruction type with the same small library.
Use all the sites in two roles. The library must also cover singleton
and full special cases. -/
namespace Pinwheel.Collective.Flow.Row

open Duplex Screen

variable {ι C : Type} {g : List ι} {x y d : Mask ι} {m : Bool} {p : Nat}

structure Library (ι C : Type) where
  proper : Mask ι → List C
  full : Mask ι → List C
  put : Mask ι → List C
  mark : Mask ι → C

variable [DecidableEq ι] [DecidableEq (Mask ι)]

def Library.allBits (l : Library ι C) : List ι → List C
  | [] => []
  | i::_ => if solo i = everybody then [l.mark everybody] else l.full (solo i)

def Library.star (l : Library ι C) (g : List ι) (y : Mask ι) :=
  if y = nobody then [] else if y = everybody then l.allBits g else l.proper y

def Library.write (l : Library ι C) (y : Mask ι) :=
  if y = nobody then [] else if y = everybody then [l.mark nobody] else l.put y

def Library.center (l : Library ι C) (g : List ι) (y : Mask ι) (m : Bool) :=
  if m then l.write y else l.star g y

def Library.code (l : Library ι C) (g : List ι) (e : InPlace.Edit (Mask ι)) :=
  l.star g e.a ++ l.center g (InPlace.swap nobody e.a e.b) e.merge ++ l.star g e.a

def run (emit : C → Action ι) (g : List ι) (s : Pool ι) (w : List C) :=
  finish g s (w.map emit)

structure Correct (l : Library ι C) (g : List ι) (emit : C → Action ι) : Prop where
  valid : ∀ w : List C, Valid (w.map emit)
  proper : ∀ d, Role.filled d → ∀ x,
    run emit g (enroll x) (l.proper d) = enroll (InPlace.swap nobody d x)
  full : ∀ d, Role.filled d → ∀ x,
    run emit g (enroll x) (l.full d) = enroll (InPlace.swap nobody everybody x)
  put : ∀ d, Role.filled d → ∀ x,
    run emit g (enroll x) (l.put d) = enroll (InPlace.edit x ⟨nobody,d,true⟩)
  single : ∀ i : ι, solo i = everybody → ∀ x,
    run emit g (enroll x) [l.mark everybody] = enroll (InPlace.swap nobody everybody x)
  fill : ∀ x, run emit g (enroll x) [l.mark nobody] = enroll (InPlace.edit x ⟨nobody,everybody,true⟩)

structure Bounded (l : Library ι C) (p : Nat) : Prop where
  positive : 1 ≤ p
  proper : ∀ d, (l.proper d).length ≤ p
  full : ∀ d, (l.full d).length ≤ p
  put : ∀ d, (l.put d).length ≤ p

end Pinwheel.Collective.Flow.Row
