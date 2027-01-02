import Pinwheel.Collective.FlowRoute
import Pinwheel.Collective.FlowRepair
import Pinwheel.Collective.FlowPeriodicDevice

/-! Use the grant register as an address. Every function and bit at a given
width finish together. The old controller remains available afterwards. -/
namespace Pinwheel.Collective.Flow.Chain

open Duplex Colors Screen
open Admit (Graph Request)

variable {n : Nat} {f : SetOf n → SetOf n} {i : Fin n} {x : SetOf n}
  {a : Request} {b e : Graph}

def stage (f : SetOf n → SetOf n) (i : Fin n) :=
  (Periodic.fixed f ++ Periodic.observe i []).map Binary.emit

def question (n : Nat) := 5*Periodic.limit n+4

def slots (n : Nat) := 5*Periodic.limit n+10

theorem test :
    Listen.Gives (List.finRange n) (enroll x) (stage f i)
      (enroll (f x)) (question n) (!f x i) := by
  have h := (Periodic.test_vote (x:=f x) (j:=i) (l:=[]) List.mem_finRange).prefix
    (Periodic.fixed_effect (f:=f) (x:=x))
  simpa [stage,question,Periodic.fixed_clock.2] using h

theorem length : (stage f i).length = slots n := by
  simp [stage,Periodic.fixed_clock.2,Periodic.test_size,slots]

theorem layout : Route.covers (Repair.group n) id (List.finRange n) := by
  intro j
  simp [Repair.group]

theorem input {r : Request} :
    Route.region id (enroll (fun i : Fin n => r i.val)) = enroll (Repair.jobs n r) := by
  funext j
  cases j <;> rfl

def start (n : Nat) (a : Request) (b e : Graph) : SetOf n :=
  fun j => Repair.awards n a b e j.val

def program (a : Request) (b e : Graph) (f : SetOf n → SetOf n) (i : Fin n) :=
  Repair.code n a b e ++ Route.script id (stage f i)

def atSlot (n : Nat) := 2*n+1 + question n

def duration (n : Nat) := 2*n+1 + slots n

theorem after {α : Type} {g : List α} {p : α → Option (Fin n)}
    {w : List (Action α)} {s : Pool α} (r : Route.covers g p (List.finRange n))
    (h : Moves g s w (Route.region p (enroll x))) :
    Listen.Gives g s (w ++ Route.script p (stage f i)) (Route.region p (enroll (f x)))
      (w.length + question n) (!f x i) := by
  exact (r.gives test).prefix h

theorem answer :
    Listen.Gives (Repair.group n) (forget initial) (program a b e f i)
      (Route.region id (enroll (f (start n a b e)))) (atSlot n) (!f (start n a b e) i) := by
  have m : Moves (Repair.group n) (forget initial) (Repair.code n a b e)
      (Route.region id (enroll (start n a b e))) := by
    unfold start
    rw [input]
    exact Repair.moved
  have z := after (f:=f) (i:=i) layout m
  rw [Repair.sizes.2] at z
  exact z

theorem size : (program a b e f i).length = duration n := by
  rw [program,List.length_append,Repair.sizes.2,Route.size,length]
  rfl

theorem three : duration 3 = 1937 ∧ atSlot 3 = 1931 := by
  decide +kernel

open Program.StreamingReady Pipeline

variable {p q t : Nat} {board : Inhibit.Board p (Repair.Site n)} {u v : Program}
  {meter : Execution p u} {rx : Execution q v}

theorem device (d : Listen.Read board meter rx (Repair.group n) t (program a b e f i) (atSlot n) true) :
    Cadence.Sample rx (t+1)
      (stamp t (duration n) (duration n+(!f (start n a b e) i).toNat-1))
      (f (start n a b e) i = true) := by
  simpa only [size] using (answer (a:=a) (b:=b) (e:=e) (f:=f) (i:=i)).low d

end Pinwheel.Collective.Flow.Chain
