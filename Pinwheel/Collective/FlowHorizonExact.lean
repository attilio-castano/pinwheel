import Pinwheel.Collective.FlowHorizonWire
import Pinwheel.Collective.PoolingBudget

/-! Attain the upper bound with two transmitters, a fixed layout and
the same renewal and listener choices on every message. No input-dependent
end time or receiver programming. -/
namespace Pinwheel.Collective.Flow.Horizon

open Duplex
open Screen (Mask nobody everybody enroll)

variable {ι : Type} {g : List ι} {x : Mask ι} {t k j : Nat} {v : ι → Offer}
  {l : List (ι → Offer)} {s : Pool (ι ⊕ Address t)}
  {i : ι} {a : Address t} {b : Bool}
variable {p q : Option (List Pair)} {m : List (ι → Offer)}

def senders : List Bool := [false,true]

def provide (x : Pair) (j : Bool) :=
  if j then (if x.right then Offer.right else .silent)
  else (if x.left then .left else .silent)

def request (t : Nat) (p : Option (List Pair)) := (transmit t p).map provide

def bank (t : Nat) (p : Option (List Pair)) : Installation (Bool ⊕ Address t) (Address t) :=
  ⟨layout senders t,initial,code t 0 (request t p),Sum.inr⟩

theorem unchanged {r : ι ⊕ Address t} (e : l.length = m.length) :
    controls r (code t k l) = controls r (code t k m) := by
  induction l generalizing m k
  · cases m <;> simp_all [code]
  rename_i v l ih
  cases m
  · simp at e
  rename_i u m
  have a : l.length = m.length := by simpa using e
  have f : l.isEmpty = m.isEmpty := by cases l <;> cases m <;> simp_all
  rw [code,code,controls,controls,List.map_cons,List.map_cons,←controls,←controls,ih a,f]
  rfl

theorem supply (x : Pair) : choice senders everybody (provide x) = x := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem sent : (request t p).map (choice senders everybody) = transmit t p := by
  simp [request,List.map_map,Function.comp_def,supply]

theorem time (a : p ∈ alphabet t) : (bank t p).code.length = t := by
  simp only [bank,duration_code,request,List.length_map,duration a]

theorem fixed (t : Nat) : Fixed (bank t) (alphabet t) := by
  intro p a q b i
  refine ⟨rfl,unchanged ?_⟩
  simp [request,duration a,duration b]

theorem leave (t : Nat) (p : Option (List Pair)) :
    Moves (layout senders t) (forget initial) (bank t p).code
      (enroll (Sum.elim everybody (reading t p))) := by
  have a := handoff (t:=t) (g:=senders) (x:=everybody) (l:=request t p)
  rw [sent,represents] at a
  have h : enroll (Sum.elim everybody everybody) = (forget initial : Pool (Bool ⊕ Address t)) := by
    funext i; cases i <;> rfl
  rw [h] at a
  exact a

theorem values (t : Nat) : Registers (bank t) (alphabet t) (reading t) := by
  intro p _ i
  obtain ⟨r,m,b⟩ := leave t p
  have e := (congrArg Report.finish (m initial rfl)).trans b
  change forget (play (layout senders t) initial (bank t p).code).finish = _ at e
  change forget (play (layout senders t) initial (bank t p).code).finish (.inr i) = _
  rw [e]
  simp [enroll,Screen.showAt,nobody,bitState]

theorem exact_size (t : Nat) :
    (alphabet t).Nodup ∧ (alphabet t).length = size t ∧
    Fixed (bank t) (alphabet t) ∧ Registers (bank t) (alphabet t) (reading t) ∧
    (∀ p ∈ alphabet t, (bank t p).code.length = t) ∧
    (∀ p ∈ alphabet t, ∀ q ∈ alphabet t, reading t p = reading t q → p = q) ∧
    (layout senders t).length = 2+t+(t-1) := by
  exact ⟨distinct t,size_eq t,fixed t,values t,fun _ => time,fun _ a _ b => separate a b,port_count⟩

theorem receivers {r : Nat} (out : Option (List Pair) → Fin r → Bool)
    (inj : ∀ p ∈ alphabet t, ∀ q ∈ alphabet t, out p = out q → p = q) :
    t+(t-1) ≤ r := by
  have j := (Pairs.flags.arrows r).bound (f:=out) (distinct t) inj
  cases t
  · omega
  rename_i t
  by_cases k : 2*t < r
  · omega
  have a : 2^r ≤ 2^(2*t) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_mul,show 2^2 = 4 by rfl] at a
  have e := formula (t+1)
  rw [Nat.pow_succ] at e
  omega

end Pinwheel.Collective.Flow.Horizon
