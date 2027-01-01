import Pinwheel.Collective.AdmitPair

/-! Rank the lower triangle by rows and represent all graphs as fixed-width messages. -/
namespace Pinwheel.Collective.Admit

open Inhibit

variable {i j k m n t b : Nat} {e : Graph} {r : Request}
  {g : Group Nat} {h : List Nat} {s : States Nat}

def edges : Nat → Nat
  | 0 => 0
  | n+1 => edges n + n

def rank (j i : Nat) := edges j + i

abbrev Message (b : Nat) := Fin b → Bool

structure Fixed (n b : Nat) where
  enc : Graph → Message b
  dec : Request → Message b → Bool
  correct : ∀ e r, dec r (enc e) = parity e r n

def graph (x : Message b) : Graph :=
  fun j i => if h : rank j i < b then x ⟨rank j i,h⟩ else false

theorem triangular (n : Nat) : 2*edges n+n = n*n := by
  induction n
  · rfl
  · rename_i n ih
    rw [edges,Nat.mul_add,Nat.succ_mul n (n+1),Nat.mul_succ n n]
    omega

theorem below (le : m ≤ n) : edges m ≤ edges n := by
  induction le
  · exact Nat.le_refl _
  · rw [edges]
    omega

theorem valid (lt : i < j) (bound : j < n) : rank j i < edges n := by
  have := below bound
  rw [edges] at this
  unfold rank
  omega

theorem locate (k : Fin (edges n)) : ∃ j i, i < j ∧ j < n ∧ rank j i = k.val := by
  induction n
  · exact Fin.elim0 k
  rename_i n ih
  by_cases lt : k.val < edges n
  · obtain ⟨j,i,a,b,c⟩ := ih ⟨k,lt⟩
    exact ⟨j,i,a,by omega,c⟩
  · have p : k.val < edges n + n := k.isLt
    exact ⟨n,k.val-edges n,by omega,by omega,by unfold rank; omega⟩

theorem Fixed.inject (z : Fixed n b) :
    Function.Injective (fun x : Message (edges n) => z.enc (graph x)) := by
  intro x y same
  funext k
  obtain ⟨j,i,lt,bound,p⟩ := locate k
  have h := congrArg (z.dec (both i j)) same
  dsimp only at h
  rw [z.correct,z.correct,query _ lt bound,query _ lt bound] at h
  simpa [graph,p,k.isLt] using h

end Pinwheel.Collective.Admit
