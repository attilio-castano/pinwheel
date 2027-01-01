import Pinwheel.Collective.DispatchJobs

/-! What a vehicle and a job learn from their own two dates, even after an
arbitrary common prefix. -/
namespace Pinwheel.Collective.Dispatch

open Standings (Field label hasZero)
open Opportunity (Role Round after remains Legal bids winner observed message)
open Port (cover desk car)

variable {n s a j m k t u : Nat} {g : List (Port n)} {l : Field (Port n)}
  {x : Matrix n s} {b : Pool n} {F : Format n s} {v : Fin n}
  {p : Offer s} {d : Plan s} {r : Price s} {z : Port n}

open Opportunity (pool receipt Valid at_exit complete)

variable {f : Nat → Format n s} {xs : List (Round (Port n))}

def assignments (xs : List (Round (Port n))) (f : Nat → Format n s)
    (x : Matrix n s) (d : Plan s) (m : Nat) :=
  xs ++ rows f x d xs.length 0 m

theorem desk_exit (q : Ready g l t (k+1)) (h : Good F)
    (e : free l = before x b d j) :
    hired x b d j = false ↔
      l (desk t) = true ∧ remains g l (contest t F x (d j) j) (desk t) = false := by
  have y := q.reserve (F:=F) (x:=x) (p:=d j) (j:=j)
  rw [hired,←e]
  simp only [remains,y.2.1,y.2.2,true_and,if_true,bne_eq_false_iff_eq,desk_wins q h]

theorem local_event (q : Ready g (pool g l xs) xs.length m) (h : ∀ j, Good (f j))
    (e : free (pool g l xs) = b) (lt : j < m) :
    let bills := receipt g l (assignments xs f x d m)
    (∀ v, bills (car v) = xs.length+j+1 ↔ taken x b d j v = true) ∧
    (bills (desk (xs.length+j)) = xs.length+j+1 ↔ hired x b d j = false) := by
  obtain ⟨k,rfl⟩ : ∃ k, m = j+(k+1) := ⟨m-j-1,by omega⟩
  have z := through (m:=j) q h (show free (pool g l xs) = before x b d 0 from e)
  dsimp only at z ⊢
  rw [Nat.zero_add] at z
  rw [assignments,split_at,Nat.zero_add,rows,←List.append_assoc]
  have y := (Opportunity.compose (g:=g) (h:=l) (a:=l) (i:=cover) (xs:=xs)
    (ys:=rows f x d xs.length 0 j)).2.2.1
  have w : xs.length+j = (xs ++ rows f x d xs.length 0 j).length := by
    rw [List.length_append,rows_length.1]
  constructor
  · intro i
    rw [w,exit_at,y,←w]
    exact (retired z.1 (h j) z.2).symm
  rw [w,exit_at,y,←w]
  exact (desk_exit z.1 (h j) z.2).symm

theorem former (p : u < t) : pool g l (rows f x d t j m) (desk u) = l (desk u) := by
  induction m generalizing t j l
  · rfl
  rename_i m ih
  rw [rows,Opportunity.pool_cons,ih (by omega)]
  simp [after,remains,bids,contest,office,Nat.ne_of_lt p,Opportunity.allows]

theorem job_owner (q : Ready g (pool g l xs) xs.length m) (h : ∀ j, Good (f j))
    (e : free (pool g l xs) = b) (lt : j < m) :
    pool g l (assignments xs f x d m) (desk (xs.length+j)) = hired x b d j := by
  obtain ⟨k,rfl⟩ : ∃ k, m = j+(k+1) := ⟨m-j-1,by omega⟩
  have w := through (m:=j) q h (show free (pool g l xs) = before x b d 0 from e)
  dsimp only at w
  rw [Nat.zero_add] at w
  rw [assignments,(Opportunity.compose (h:=l) (i:=cover)).2.2.1,split_at,
    (Opportunity.compose (h:=l) (i:=cover)).2.2.1,Nat.zero_add,rows,Opportunity.pool_cons]
  rw [former (by omega),remained w.1 (h _),w.2]
  rfl

theorem available (q : Ready g (pool g l xs) xs.length m) (h : ∀ j, Good (f j))
    (e : free (pool g l xs) = b) :
    free (pool g l (assignments xs f x d m)) = before x b d m := by
  rw [assignments,(Opportunity.compose (h:=l) (i:=cover)).2.2.1]
  have w := through (m:=m) (k:=0) q h (show free (pool g l xs) = before x b d 0 from e)
  simpa using w.2

structure Issued (x : Matrix n s) (b : Pool n) (d : Plan s) (t m : Nat)
    (bill : Port n → Nat) : Prop where
  invited : ∀ v, t < bill (car v) ↔ b v = true
  booked : ∀ v j, j < m → (bill (car v) = t+j+1 ↔ taken x b d j v = true)
  waiting : ∀ v, bill (car v) = t+m+1 ↔ before x b d m v = true
  owners : ∀ j, j < m →
    bill (desk (t+j)) = if hired x b d j then t+m+1 else t+j+1

theorem issued (q : Ready g (pool g l xs) xs.length m) (h : ∀ j, Good (f j))
    (e : free (pool g l xs) = b) :
    Issued x b d xs.length m (receipt g l (assignments xs f x d m)) := by
  have y : (assignments xs f x d m).length = xs.length+m := by
    rw [assignments,List.length_append,rows_length.1]
  constructor
  · intro i
    rw [assignments,threshold,←e]
    rfl
  · exact fun i j lt => (local_event q h e lt).1 i
  · intro i
    rw [←y,(Opportunity.meanings (k:=0)).2.1,←available q h e]
    rfl
  intro j lt
  cases u : hired x b d j
  · exact ((local_event q h e lt).2).mpr u
  have w := (job_owner q h e lt).trans u
  simpa [y] using complete w

end Pinwheel.Collective.Dispatch
