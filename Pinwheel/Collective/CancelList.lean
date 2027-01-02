import Pinwheel.Collective.CancelFair
import Pinwheel.Collective.AdmitEdges

/-! One occurrence per unordered pair. Order the list by increasing desired first encounter time. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}
  {es : List (ι × ι)} {rho : ι → ι → Nat}

def allPairs : List ι → List (ι × ι)
  | [] => []
  | i::xs => xs.map (fun j => (i,j)) ++ allPairs xs

def hasEdge (es : List (ι × ι)) (x y : ι) := (x,y) ∈ es ∨ (y,x) ∈ es

def onSet (xs : List ι) (es : List (ι × ι)) :=
  ∀ i j, (i,j) ∈ es → i ∈ xs ∧ j ∈ xs ∧ i ≠ j

def complete (xs : List ι) (es : List (ι × ι)) :=
  ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → hasEdge es i j

def symmetric (rho : ι → ι → Nat) := ∀ x y, rho x y = rho y x

def sorted (rho : ι → ι → Nat) (es : List (ι × ι)) :=
  es.Pairwise fun e f => rho e.1 e.2 ≤ rho f.1 f.2

def sooner (rho : ι → ι → Nat) (x y z : ι) :=
  rho x y < rho x z ∧ rho x y < rho y z

theorem pair_size (xs : List ι) : (allPairs xs).length = Admit.edges xs.length := by
  induction xs
  · rfl
  rename_i i xs ih
  rw [allPairs,List.length_append,List.length_map,ih,List.length_cons,Admit.edges,Nat.add_comm]

theorem belongs (nod : xs.Nodup) : onSet xs (allPairs xs) := by
  induction xs
  · simp [onSet,allPairs]
  rename_i x xs ih
  obtain ⟨a,b⟩ := List.nodup_cons.mp nod
  intro i j m
  simp [allPairs] at m
  rcases m with ⟨e,mem⟩|e
  · grind
  have := ih b i j e
  simp
  grind

theorem cover (xs : List ι) : complete xs (allPairs xs) := by
  induction xs
  · simp [complete]
  rename_i x xs ih
  intro i a j b ne
  simp [hasEdge,allPairs]
  simp at a b
  unfold complete hasEdge at ih
  grind

theorem order (nod : xs.Nodup) (rho : ι → ι → Nat) :
    ∃ es, sorted rho es ∧ es.length = Admit.edges xs.length ∧ onSet xs es ∧ complete xs es := by
  let le (i j : ι × ι) := decide (rho i.1 i.2 ≤ rho j.1 j.2)
  have p := List.mergeSort_perm (allPairs xs) le
  refine ⟨_,?_,p.length_eq.trans (pair_size xs),
    fun i j a => belongs nod i j (p.subset a),?_⟩
  · have a (x y) : (le x y || le y x) = true := by simp [le,Nat.le_total]
    have b (x y z) : le x y = true → le y z = true → le x z = true := by
      simp only [le,decide_eq_true_eq]
      exact Nat.le_trans
    simpa [le,sorted] using List.pairwise_mergeSort b a (allPairs xs)
  intro i a j b ne
  exact (cover xs i a j b ne).imp (fun h => p.symm.subset h) (fun h => p.symm.subset h)

theorem add_edge : hasEdge ((a,b)::es) x y ↔
    (x = a ∧ y = b ∨ x = b ∧ y = a) ∨ hasEdge es x y := by
  simp [hasEdge]
  grind

theorem sorted.head (h : sorted rho ((a,b)::es)) (s : symmetric rho)
    (m : hasEdge ((a,b)::es) x y) : rho a b ≤ rho x y := by
  have first (i j : ι) (mem : (i,j) ∈ (a,b)::es) : rho a b ≤ rho i j := by
    rcases List.mem_cons.mp mem with e|e
    · cases e; exact Nat.le_refl _
    exact (List.pairwise_cons.mp h).1 (i,j) e
  rcases m with e|e
  · exact first _ _ e
  rw [s x y]
  exact first _ _ e

end Pinwheel.Collective.Cancel
