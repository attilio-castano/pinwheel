import Pinwheel.Collective.FlowPeriodicClock

/-! Uniform in width, table, input and entry phases. Even the number of
periods can be chosen before the function, with no host branch in flight. -/
namespace Pinwheel.Collective.Flow.Periodic

open Binary Colors Screen Duplex

variable {n t : Nat} {f : SetOf n → SetOf n} {x : SetOf n}
local instance tableEq : DecidableEq (SetOf n) := InPlace.equal

def blockAt (s : Hub.Step (SetOf n)) :=
  let g := List.finRange n
  route ctrl (atZero g) g s.to s.merge

def table (f : SetOf n → SetOf n) := Hub.compile blockAt f

def cycles (n : Nat) := if n = 1 then 2 else 12*(n-1)

def limit (n : Nat) := (cycles n+cycles n)*2^n

def fixed (f : SetOf n → SetOf n) := pad (limit n) (table f)

theorem route_contract : Hub.Implements (n:=n) blockAt emit := by
  intro s z
  exact route_ok (op:=ctrl) (base:=atZero (List.finRange n)) List.mem_finRange
    (List.nodup_finRange _) (fun _ _ d _ => control_ok List.mem_finRange d)
    (fun _ _ _ => edge List.mem_finRange (List.nodup_finRange _))

theorem route_price : Hub.Priced (n:=n) blockAt (5*cycles n) (5*cycles n) := by
  intro s
  have p := List.length_filter_le s.to (List.finRange n)
  rw [List.length_finRange] at p
  unfold blockAt
  dsimp only
  rw [route_size (fun _ _ => control_price) (fun _ => edge_price List.mem_finRange),List.length_finRange]
  simp only [ite_self,cycles]
  split <;> split <;> omega

theorem enough : (table f).length ≤ 5*limit n := by
  rw [limit,←Nat.mul_assoc,Nat.mul_add]
  exact route_price.table (by omega)

theorem clock : Follows (table f) := by
  exact Follows.fold (u:=blockAt) (fun _ => follows_route)

theorem universal :
    Does (List.finRange n) (enroll x) (table f) (enroll (f x)) := by
  exact route_contract.table

theorem fixed_clock :
    (fixed f).map Prod.fst = rhythm (limit n) ∧ (fixed f).length = 5*limit n := by
  have h := padded (clock (f:=f)) enough
  exact ⟨h,length_of h⟩

theorem fixed_effect : Does (List.finRange n) (enroll x) (fixed f) (enroll (f x)) := by
  exact universal.thenDo (same List.mem_finRange)

def schedule (k : Nat) (w : List (SetOf n)) := (rhythm k).zip w

def bits (f : SetOf n → SetOf n) := (fixed f).map Prod.snd

theorem reconstruct {ι : Type} (l : List (Bool × Mask ι)) :
    (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l <;> simp_all

theorem only_local :
    (bits f).length = 5*limit n ∧
    Does (List.finRange n) (enroll x) (schedule (limit n) (bits f)) (enroll (f x)) := by
  obtain ⟨h,e⟩ := fixed_clock (f:=f)
  rw [bits,List.length_map,e,schedule,←h,reconstruct]
  exact ⟨rfl,fixed_effect⟩

end Pinwheel.Collective.Flow.Periodic
