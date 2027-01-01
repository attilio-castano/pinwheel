import Pinwheel.Collective.DispatchHire

/-! A queue may mix formats. Each job runs with its own desk, the same vehicles
and the current results of all earlier contests. -/
namespace Pinwheel.Collective.Dispatch

open Standings (Field label hasZero)
open Opportunity (Role Round after remains Legal bids winner observed message)
open Port (cover desk car)

variable {n s a j m k t u : Nat} {g : List (Port n)} {l : Field (Port n)}
  {x : Matrix n s} {b : Pool n} {F : Format n s} {v : Fin n}
  {p : Offer s} {d : Plan s} {r : Price s} {z : Port n}

open Opportunity (pool receipt Valid at_exit complete)

variable {f : Nat → Format n s}

def rows (f : Nat → Format n s) (x : Matrix n s) (d : Plan s) :
    Nat → Nat → Nat → List (Round (Port n))
  | _,_,0 => []
  | t,j,k+1 => contest t (f j) x (d j) j :: rows f x d (t+1) (j+1) k

def slots (f : Nat → Format n s) : Nat → Nat → Nat
  | _,0 => 0
  | j,k+1 => (f j).width+1 + slots f (j+1) k

def taken (x : Matrix n s) (b : Pool n) (d : Plan s) (j : Nat) :=
  takes x j (before x b d j) (d j)

def hired (x : Matrix n s) (b : Pool n) (d : Plan s) (j : Nat) :=
  appointment x j (before x b d j) (d j)

theorem rows_length :
    (rows f x d t j k).length = k ∧ Opportunity.length (rows f x d t j k) = slots f j k := by
  induction k generalizing j t
  · exact ⟨rfl,rfl⟩
  rename_i k ih
  simp only [rows,List.length_cons,Opportunity.length,contest_size,slots,ih.1,ih.2,and_self]

theorem split_at : rows f x d t j (k+u) =
    rows f x d t j k ++ rows f x d (t+k) (j+k) u := by
  induction k generalizing j t
  · simp [rows]
  rename_i k ih
  rw [Nat.succ_add,rows,rows,ih,List.cons_append]
  simp [Nat.add_comm,Nat.add_left_comm]

theorem rows_valid (e : cover ∈ g) (h : ∀ j, Good (f j)) : Valid g shield (rows f x d t j k) := by
  induction k generalizing t j
  · simp [Valid,rows]
  rename_i k ih
  intro v mv
  rw [rows,List.mem_cons] at mv
  rcases mv with rfl|u
  · exact (h _).legal e
  exact ih _ u

theorem next_job (q : Ready g l t (k+1)) (h : Good F) (e : free l = before x b d j) :
    Ready g (after g l (contest t F x (d j) j)) (t+1) k ∧
    free (after g l (contest t F x (d j) j)) = before x b d (j+1) := by
  exact ⟨q.advance (roles:=fun _ => .bid) rfl,by rw [free_next q h,e,before]⟩

theorem through (q : Ready g l t (m+k)) (h : ∀ j, Good (f j))
    (e : free l = before x b d j) :
    let l' := pool g l (rows f x d t j m)
    Ready g l' (t+m) k ∧ free l' = before x b d (j+m) := by
  induction m generalizing t j l
  · simpa [rows,pool] using And.intro (show Ready g l t k by simpa using q) e
  rename_i m ih
  rw [Nat.succ_add] at q
  obtain ⟨u,y⟩ := next_job q (h j) e
  dsimp only
  rw [rows,Opportunity.pool_cons]
  simpa only [Nat.add_assoc,Nat.add_comm 1] using ih u y

theorem retired (q : Ready g l t (k+1)) (h : Good F)
    (e : free l = before x b d j) :
    taken x b d j v = true ↔
      l (car v) = true ∧ remains g l (contest t F x (d j) j) (car v) = false := by
  change _ ↔ free l v = true ∧ _
  rw [taken,←e]
  have u : bids (contest t F x (d j) j) (car v) = true := by simp [bids,contest,office]
  cases y : free l v
  · exact iff_of_false (fun a => Bool.noConfusion (y.symm.trans (present a))) (fun a => Bool.noConfusion a.1)
  simp only [true_and,remains,u,if_true,bne_eq_false_iff_eq,hire q h y]

variable {ys xs : List (Round (Port n))} {row : Round (Port n)}

theorem below_end (q : pool g l xs z = false) : receipt g l xs z ≤ xs.length := by
  cases p : l z
  · rw [(Opportunity.eliminated p).2]
    omega
  obtain ⟨us,w,vs,rfl,m,y⟩ := Opportunity.event p q
  rw [at_exit m y,List.length_append,List.length_cons]
  omega

theorem threshold : xs.length < receipt g l (xs++ys) z ↔ pool g l xs z = true := by
  have a := (Opportunity.compose (h:=l) (a:=l) (g:=g) (i:=z) (xs:=xs) (ys:=ys)).2.2.2.2
  cases e : pool g l xs z
  · have b := below_end e
    have c := (Opportunity.eliminated (g:=g) (vs:=ys) e).2
    rw [e,c] at a
    simp at a
    exact iff_of_false (by omega) Bool.false_ne_true
  have b := complete e
  have c : receipt g (pool g l xs) ys z ≠ 0 := by
    rw [ne_eq,(Opportunity.meanings (k:=0)).1,e]
    simp
  rw [e,b] at a
  simp at a
  exact iff_of_true (by omega) rfl

theorem exit_at : receipt g l (xs ++ row::ys) z = xs.length + 1 ↔
    pool g l xs z = true ∧ remains g (pool g l xs) row z = false := by
  refine ⟨?_,fun p => at_exit p.1 p.2⟩
  intro e
  have a : pool g l xs z = true := (threshold (ys:=row::ys)).mp (by omega)
  have b : ¬pool g l (xs++[row]) z = true := by
    rw [←threshold (ys:=ys),List.append_assoc,List.singleton_append,e,List.length_append]
    simp
  rw [(Opportunity.compose (h:=l) (i:=z)).2.2.1,Opportunity.pool_cons] at b
  change ¬ after g (pool g l xs) row z = true at b
  exact ⟨a,by simpa [after,a] using b⟩

end Pinwheel.Collective.Dispatch
