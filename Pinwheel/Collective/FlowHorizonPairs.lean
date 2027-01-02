import Pinwheel.Collective.FlowHorizonExact

/-! Two payload bits in each nonfinal slot. One closing A pulse converts
every earlier late value in parallel. The last mark is then constant. -/
namespace Pinwheel.Collective.Flow.Horizon

open Duplex
variable {x y : Pair} {xs ys zs : List Pair} {n i j t : Nat} {p q : Option (List Pair)}

def pair (x : Pair) : Pair := ⟨!x.left,x.right⟩

def payload (xs : List Pair) := some (xs.map pair)

def portA (k : Fin n) : Address (n+1) := .inl k.castSucc
def portB (k : Fin n) : Address (n+1) := .inr ⟨k.val,by simp⟩

theorem fits (xs : List Pair) : payload xs ∈ alphabet (xs.length+1) := by
  apply available.mpr
  simp

theorem at_position (a : xs[i]? = some x) :
    entry (payload xs) i = ⟨!x.left,!x.right⟩ := by
  induction xs generalizing i
  · simp at a
  rename_i y xs ih
  cases i
  · simp at a
    subst y
    rfl
  rename_i i
  simp only [List.getElem?_cons_succ] at a
  simpa only [payload,List.map_cons,entry] using ih a

theorem read_pair (xs : List Pair) (k : Fin xs.length) :
    reading (xs.length+1) (payload xs) (portA k) = (xs.get k).left ∧
    reading (xs.length+1) (payload xs) (portB k) = (xs.get k).right := by
  have e : xs[k.val]? = some (xs.get k) := List.getElem?_eq_getElem k.isLt
  simp [reading,portA,portB,at_position e]

theorem full_rate (a : 0 < xs.length) :
    (bank (xs.length+1) (payload xs)).code.length = xs.length+1 ∧
    width (xs.length+1) = 2*xs.length ∧
    ∀ k : Fin xs.length,
      reading (xs.length+1) (payload xs) (portA k) = (xs.get k).left ∧
      reading (xs.length+1) (payload xs) (portB k) = (xs.get k).right := by
  refine ⟨time (fits _),?_,read_pair xs⟩
  simp [width,show ¬xs.length + 1 < 2 by omega]

def withoutDrain (b : Bool) : List (Action (Bool ⊕ Address 2)) :=
  [sendAt 2 0 (provide ⟨false,b⟩) true, sendAt 2 1 (provide empty) true]

def seenAt (b : Bool) (w : List (Action (Bool ⊕ Address 2))) :=
  let g := layout senders 2
  let trace := play g initial (withoutDrain b ++ w)
  (snapshot trace.words,forget trace.finish (.inr (portB (0 : Fin 1))))

theorem pending :
    seenAt false [] = (none,.ready) ∧ seenAt true [] = (none,.late) := by
  decide +kernel

theorem reveal :
    let tail := [sendAt 2 2 (provide ⟨true,false⟩) false]
    (seenAt false tail).2 = .early ∧ (seenAt true tail).2 = .ready := by
  decide +kernel

end Pinwheel.Collective.Flow.Horizon
