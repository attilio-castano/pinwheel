import Pinwheel.Collective.FlowHorizon
import Pinwheel.Collective.CrossingCount

/-! A finite alphabet of canonical snapshots. One blank or the word
strictly preceding the last early vote. Count attainable snapshots
separately from unconstrained public transcripts. -/
namespace Pinwheel.Collective.Flow.Horizon

open Duplex Crossing
variable {n t : Nat} {xs : List Pair} {b : Option (List Pair)}

def heads : List Pair := [⟨false,false⟩,⟨true,false⟩,⟨false,true⟩,⟨true,true⟩]

def histories : Nat → List (List Pair)
  | 0 => [[]]
  | n+1 => (grid heads (histories n)).map (fun p => p.1::p.2)

def alphabet : Nat → List (Option (List Pair))
  | 0 => [none]
  | n+1 => alphabet n ++ (histories n).map some

def size (n : Nat) := (4^n+2)/3

theorem head_mem (x : Pair) : x ∈ heads := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem count (n : Nat) : (histories n).length = 4^n := by
  induction n
  · rfl
  rename_i n ih
  rw [histories,List.length_map,grid.length,ih,Nat.pow_succ,Nat.mul_comm]
  rfl

theorem occurs : xs ∈ histories n ↔ xs.length = n := by
  induction n generalizing xs
  · simp [histories]
  rename_i n ih
  rw [histories]
  constructor
  · intro e
    obtain ⟨⟨a,w⟩,p,rfl⟩ := List.mem_map.mp e
    simp [ih.mp (grid.mem.mp p).2]
  intro e
  cases xs
  · simp at e
  rename_i a w
  exact List.mem_map.mpr ⟨(a,w),grid.mem.mpr ⟨head_mem _,ih.mpr (by simpa using e)⟩,rfl⟩

theorem unique (n : Nat) : (histories n).Nodup := by
  induction n
  · simp [histories]
  rename_i n ih
  rw [histories]
  apply image (grid.unique (by decide +kernel) ih)
  rintro ⟨x,xs⟩ _ ⟨y,ys⟩ _ k
  simpa using k

theorem blank (n : Nat) : none ∈ alphabet n := by
  induction n
  · exact List.mem_cons_self
  rename_i n ih
  rw [alphabet]
  exact List.mem_append_left _ ih

theorem available : some xs ∈ alphabet n ↔ xs.length < n := by
  induction n
  · simp [alphabet]
  rename_i n ih
  simp [alphabet,ih,occurs]
  omega

theorem label (xs : List Pair) : snapshot xs ∈ alphabet xs.length := by
  cases e : snapshot xs
  · exact blank _
  exact available.mpr (before e)

theorem distinct (n : Nat) : (alphabet n).Nodup := by
  induction n
  · simp [alphabet]
  rename_i n ih
  rw [alphabet,List.nodup_append]
  refine ⟨ih,image (unique n) (fun _ _ _ _ => Option.some.inj),?_⟩
  intro x p y q e
  obtain ⟨l,k,rfl⟩ := List.mem_map.mp q
  subst x
  have a := available.mp p
  have b := occurs.mp k
  omega

theorem formula (n : Nat) : 3*(alphabet n).length = 4^n+2 := by
  induction n
  · rfl
  rename_i n ih
  rw [alphabet,List.length_append,List.length_map,count,Nat.pow_succ]
  omega

theorem size_eq (n : Nat) : (alphabet n).length = size n := by
  have h := formula n
  unfold size
  omega

structure Installation (ι ρ : Type) where
  group : List ι
  start : States ι
  code : List (Action ι)
  port : ρ → ι

variable {α ρ : Type} {ι : α → Type} {src : List α}
  {runAt : (x : α) → Installation (ι x) ρ} {out : α → ρ → Bool}

def Installation.report {κ : Type} (r : Installation κ ρ) :=
  play r.group r.start r.code

def Fixed (runAt : (x : α) → Installation (ι x) ρ) (src : List α) :=
  ∀ x ∈ src, ∀ y ∈ src, ∀ i,
    (runAt x).start ((runAt x).port i) = (runAt y).start ((runAt y).port i) ∧
    controls ((runAt x).port i) (runAt x).code =
    controls ((runAt y).port i) (runAt y).code

def Registers (runAt : (x : α) → Installation (ι x) ρ) (src : List α) (out : α → ρ → Bool) :=
  ∀ x ∈ src, ∀ i, forget (runAt x).report.finish ((runAt x).port i) = bitState (out x i)

theorem capacity (d : src.Nodup) (u : Fixed runAt src) (v : Registers runAt src out)
    (s : ∀ x ∈ src, (runAt x).code.length = t)
    (r : ∀ x ∈ src, ∀ y ∈ src, out x = out y → x = y) :
    src.length ≤ size t := by
  let tag := fun x => snapshot (runAt x).report.words
  have unique : (src.map tag).Nodup := by
    apply image d
    intro x a y b e
    apply r x a y b
    funext i
    exact direct (u x a y b i).1 (u x a y b i).2 e (v x a i) (v y b i)
  have h : src.map tag ⊆ alphabet t := by
    intro l m
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp m
    have k := label (runAt x).report.words
    rwa [Installation.report,Duplex.size,s x a] at k
  simpa only [List.length_map,size_eq] using unique.length_le_of_subset h

def width (t : Nat) := if t < 2 then t else 2*(t-1)

theorem tight (t : Nat) : 2^width t ≤ size t ∧ size t < 2^(width t+1) := by
  cases t
  · decide +kernel
  rename_i t
  cases t
  · decide +kernel
  rename_i t
  change 2^width (t+2) ≤ size (t+2) ∧ size (t+2) < 2^(width (t+2)+1)
  have h := formula (t+2)
  have e : 2^width (t+2) = 4^(t+1) := by
    rw [width,if_neg (by omega),show t+2-1 = t+1 by omega,Nat.pow_mul]
  have j : 1 < 4^(t+1) := Nat.one_lt_pow (by omega) (by decide)
  rw [Nat.pow_succ 2 (width (t+2)),e,←size_eq]
  rw [Nat.pow_succ] at h
  omega

theorem bits : 2^n ≤ size t ↔ n ≤ width t := by
  constructor
  · intro h
    have e := Nat.lt_of_le_of_lt h (tight t).2
    have p := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp e
    omega
  intro h
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h) (tight t).1

end Pinwheel.Collective.Flow.Horizon
