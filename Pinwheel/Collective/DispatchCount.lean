import Pinwheel.Collective.DispatchLastBit

/-! One selection per job. Turn a series of occupancy questions into a count
using a single static list of contact masks. -/
namespace Pinwheel.Collective.Dispatch

open Standings (Field label hasZero)
open Opportunity (Role Round after remains Legal bids winner observed message)
open Port (cover desk car)

variable {n s a j m k t u : Nat} {g : List (Port n)} {l : Field (Port n)}
  {x : Matrix n s} {b : Pool n} {F : Format n s} {v : Fin n}
  {p : Offer s} {d : Plan s} {r : Price s} {z : Port n}

open Opportunity (pool receipt Valid at_exit complete)

variable {f : Nat → Format n s} {xs : List (Round (Port n))}

open Duplex (Pair total meets empty)
open Standings (timed selectAt)

variable {mask : Nat → Pair} {clock : Nat} {ms ns : List Pair} {pick : Word}

def count (w : Word) : Nat → Nat → Nat
  | _,0 => 0
  | j,k+1 => (w j).toNat + count w (j+1) k

def chooseBits (pick w : Word) : Word := fun j => pick j && w j

def overhead (f : Nat → Format n s) (pick : Word) : Nat → Nat → Nat
  | _,0 => 0
  | j,k+1 => fee (f j).width (pick j) + overhead f pick (j+1) k

def controls (f : Nat → Format n s) (pick : Word) : Nat → Nat → List Pair
  | _,0 => []
  | j,k+1 => control (f j).width (pick j) (controls f pick (j+1) k)

structure Supports (f : Nat → Format n s) (pick : Word) : Prop where
  all : ∀ j, Good (f j)
  some : ∀ j, pick j = true → Tagged (f j)

variable {w : Word}

theorem price_of : overhead f pick j k + count pick j k = slots f j k := by
  induction k generalizing j
  · rfl
  rename_i k ih
  rw [overhead,fee,count,slots,←ih]
  cases pick j <;> simp <;> omega

theorem one_job : count (chooseBits (fun i => i == t) w) j k =
    if j ≤ t ∧ t < j+k then (w t).toNat else 0 := by
  induction k generalizing j
  · simp [count]
    omega
  rename_i k ih
  rw [count,ih,chooseBits]
  by_cases p : j = t
  · subst j
    simp [show ¬ t + 1 ≤ t by omega]
  simp only [beq_eq_false_iff_ne.mpr p,Bool.false_and,Bool.toNat_false,Nat.zero_add]
  split <;> split <;> omega

theorem all_jobs : count (chooseBits (fun _ => true) w) j k = count w j k := by
  have e : chooseBits (fun _ => true) w = w := by
    funext i
    simp [chooseBits]
  rw [e]

theorem billing (m : Ready g l t k) (h : Supports f pick) (e : free l = before x b d j)
    (p : timed mask clock (controls f pick j k)) :
    total mask clock (Opportunity.replies g l (rows f x d t j k)) =
      overhead f pick j k + count (chooseBits pick (staffed x b d)) j k := by
  induction k generalizing t j l clock
  · rfl
  rename_i k ih
  rw [controls] at p
  rw [rows,Opportunity.replies,overhead,count]
  obtain ⟨u,z⟩ := next_job m (h.all j) e
  have y := contest_meter (x:=x) (p:=d j) (j:=j) m (h.all j) (h.some j)
    (ns:=Opportunity.replies g (after g l (contest t (f j) x (d j) j))
      (rows f x d (t+1) (j+1) k)) p
  rw [y.2,ih u z y.1,e]
  have u' : filled x j (before x b d j) (d j) = staffed x b d j := rfl
  simp only [u',chooseBits]
  omega

theorem output_length (g : List (Port n)) (l : Field (Port n))
    (xs : List (Round (Port n))) : (Opportunity.replies g l xs).length = Opportunity.length xs := by
  induction xs generalizing l
  · rfl
  rename_i row xs ih
  simp [Opportunity.replies,Opportunity.length,message,observed,binary_length,ih]
  omega

def masks (xs : List (Round (Port n))) (f : Nat → Format n s) (pick : Word)
    (m clock : Nat) :=
  selectAt clock (List.replicate (Opportunity.length xs+1) empty ++ controls f pick 0 m)

def offset (xs : List (Round (Port n))) (f : Nat → Format n s) (pick : Word) (m : Nat) :=
  Opportunity.length xs+1 + overhead f pick 0 m

theorem starts :
    timed (masks xs f pick m clock) clock
      (List.replicate (Opportunity.length xs+1) empty ++ controls f pick 0 m) := by
  apply Standings.clocked
  intro i
  simp [masks,selectAt]

theorem bill_address (q : Ready g (pool g l xs) xs.length m)
    (h : Supports f pick) (e : free (pool g l xs) = b) :
    Opportunity.address g l (assignments xs f x d m) (masks xs f pick m clock) clock =
      offset xs f pick m + count (chooseBits pick (staffed x b d)) 0 m := by
  let pre := Opportunity.transcript g l xs
  have z : pre.length = Opportunity.length xs + 1 := by simp [pre,Opportunity.transcript,output_length]
  have a := starts (xs:=xs) (f:=f) (pick:=pick) (m:=m) (clock:=clock)
  rw [←z] at a
  obtain ⟨u,y⟩ := Standings.pad (ns:=Opportunity.replies g (pool g l xs) (rows f x d xs.length 0 m)) a
  rw [Opportunity.address,assignments,Opportunity.transcript,
    (Opportunity.compose (h:=l) (i:=cover)).2.2.2.1,←List.cons_append,←Opportunity.transcript,y,
    billing q h (j:=0) (x:=x) (d:=d) (b:=b) e u,z,offset,←Nat.add_assoc]

theorem slot_price : offset xs f pick m + count pick 0 m =
    Opportunity.length (assignments xs f x d m)+1 := by
  rw [offset,Nat.add_assoc,price_of,assignments,
    (Opportunity.compose (h:=initial (fun _ => false)) (i:=cover) (g:=[]) (a:=shield)).2.1,
    rows_length.2]
  omega

theorem tasks (q : Ready g (pool g l xs) xs.length m)
    (h : Supports f pick) (e : free (pool g l xs) = b) :
    Opportunity.address g l (assignments xs f x d m) (masks xs f pick m clock) clock +
      count pick 0 m =
    Opportunity.length (assignments xs f x d m)+1 + count (chooseBits pick (staffed x b d)) 0 m := by
  rw [bill_address q h e,←slot_price (pick:=pick)]
  omega

end Pinwheel.Collective.Dispatch
