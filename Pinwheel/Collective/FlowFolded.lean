import Pinwheel.Collective.FlowColumn

/-! Attain the full direct alphabet with no dedicated source sites.
The last A and last data receivers can make all the offers themselves. -/
namespace Pinwheel.Collective.Flow.Horizon

open Duplex
open Screen (everybody enroll)

variable {t j : Nat} {p : Option (List Pair)} {x : Pair}

def distributor (t : Nat) (x : Pair) : Address t → Offer :=
  Sum.elim (fun i => if i.val + 1 == t && x.left then .left else .silent)
    (fun i => if i.val + 2 == t && x.right then .right else .silent)

def share (t : Nat) (p : Option (List Pair)) := (transmit t p).map (distributor t)

def jointBank (t : Nat) (p : Option (List Pair)) : Installation (Address t) (Address t) :=
  ⟨ports t,initial,Place.send id (share t p),id⟩

theorem no_B (m : p ∈ alphabet t) (h : j < t) (e : t ≤ j+1) :
    ((transmit t p)[j]'(by rwa [duration m])).right = false := by
  cases p
  · simp [transmit,List.getElem_replicate,empty]
  rename_i l
  have a := available.mp m
  simp [transmit,List.getElem_append,show ¬j < l.length by omega,List.getElem_cons,empty]
  split <;> rfl

theorem supply_distributed (u : 0 < t) (b : x.right = true → 1 < t) :
    choice (ports t) everybody (distributor t x) = x := by
  rcases x with ⟨l,r⟩
  simp [choice,ports,distributor,everybody,List.any_map,Function.comp_def]
  constructor <;> apply Bool.eq_iff_iff.mpr <;> simp
  · have a : ∃ x : Fin t, x.val+1 = t := ⟨⟨t-1,by omega⟩,by simp; omega⟩
    grind
  constructor
  · grind
  intro m
  have h := b m
  exact .inr ⟨⟨⟨t-2,by omega⟩,by simp; omega⟩,m⟩

theorem share_length (m : p ∈ alphabet t) : (share t p).length = t := by
  simp [share,duration m]

theorem jointVotes (m : p ∈ alphabet t) :
    (share t p).map (choice (ports t) everybody) = transmit t p := by
  apply List.ext_getElem
  · rw [List.length_map,share_length m,duration m]
  intro j h a
  have k : j < t := by rwa [duration m] at a
  simp only [share,List.getElem_map]
  apply supply_distributed (by omega)
  intro e
  apply Nat.lt_of_not_ge
  intro u
  have z := no_B m k (by omega)
  rw [e] at z
  contradiction

theorem end_share (m : p ∈ alphabet t) : Place.Ended (ports t) (share t p) := by
  intro j h e
  have a := congrArg (fun l => l[j]?) (jointVotes m)
  have k : j < t := by rwa [share_length m] at h
  rw [share_length m] at e
  rw [List.getElem?_map,List.getElem?_eq_getElem h,List.getElem?_eq_getElem (by rwa [duration m]),
    Option.map_some,Option.some.injEq] at a
  rw [a,no_B m k (by omega)]

theorem arrive (m : p ∈ alphabet t) : Place.Timely id (share t p) := by
  intro j h i e
  have k : j < t := by rwa [share_length m] at h
  unfold share at h ⊢
  rw [List.getElem_map]
  cases i
  · rename_i i
    change i.val < j at e
    simp [distributor,show i.val+1 ≠ t by omega]
  rename_i i
  change i.val < j at e
  by_cases a : i.val+2 = t
  · simp [distributor,no_B m k (by omega)]
  simp [distributor,a]

theorem joint_move (m : p ∈ alphabet t) :
    Moves (ports t) (forget initial) (jointBank t p).code (enroll (reading t p)) := by
  have h := (arrive m).register (end_share m)
  rw [jointVotes m,represents] at h
  exact h

theorem no_extra (t : Nat) :
    Fixed (jointBank t) (alphabet t) ∧ Registers (jointBank t) (alphabet t) (reading t) ∧
    (∀ p ∈ alphabet t, (jointBank t p).code.length = t) ∧
    (∀ p ∈ alphabet t, ∀ q ∈ alphabet t, reading t p = reading t q → p = q) ∧
    (ports t).length = t+(t-1) := by
  refine ⟨?_,?_,?_,fun _ a _ b => separate a b,?_⟩
  · intro x a y b i
    exact ⟨rfl,Place.stable ((share_length a).trans (share_length b).symm)⟩
  · intro x a i
    obtain ⟨r,m,b⟩ := joint_move a
    have e := (congrArg Report.finish (m initial rfl)).trans b
    change forget (play (ports t) initial (jointBank t x).code).finish = _ at e
    change forget (play (ports t) initial (jointBank t x).code).finish i = _
    rw [e]
    simp [enroll,Screen.showAt,Screen.nobody,bitState]
  · intro x a
    exact Place.size.trans (share_length a)
  simp [ports]

end Pinwheel.Collective.Flow.Horizon
