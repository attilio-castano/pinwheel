import Pinwheel.Collective.ColorsPairs

/-! The first position of the reflected Gray order would be the empty
mask. Move that constant miss to the very end. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m i j : Nat} {u v : List Bool} {w : Word n}

def lift (b : Bool) (g : Flag n) : Flag (n+1) := by
  refine ⟨fun x => g.val (fun i => x i.succ) || (b && x 0),?_⟩
  intro x y
  have law := g.property (fun i => x i.succ) (fun i => y i.succ)
  unfold unite at law ⊢
  dsimp only at law ⊢
  rw [law]
  cases b <;> simp [Bool.or_left_comm,Bool.or_assoc]

def gray : (n : Nat) → Word n
  | 0 => []
  | n+1 => (gray n).map (lift false) ++ (gray n).reverse.map (lift true) ++ [literal 0]

def close (w : Word n) : Word n := w ++ [const false]

theorem volume (n : Nat) : (gray n).length+1 = 2^n := by
  induction n
  · rfl
  rename_i n ih
  simp [gray,Nat.pow_succ]
  omega

theorem lifted (w : Word n) (x : SetOf n) (a b : Bool) :
    read (w.map (lift b)) (put a x) =
      if b && a then on w.length else read w x := by
  cases a <;> cases b <;>
    simp [read, List.map_map, Function.comp_def,lift,put,on,List.map_const']

theorem missing (x : SetOf n) :
    read (gray (n+1)) (put false x) =
      read (gray n) x ++ (read (gray n) x).reverse ++ [false] := by
  rw [gray,seq,seq,lifted,lifted]
  simp [read,List.map_reverse,literal,put]

theorem present (x : SetOf n) :
    read (gray (n+1)) (put true x) = read (gray n) x ++ on (2^n) := by
  rw [gray,seq,seq,lifted,lifted,List.length_reverse,List.append_assoc,← volume]
  change read (gray n) x ++ (on (gray n).length ++ [true]) = _
  rw [on,on,List.replicate_succ']

theorem connected (n : Nat) :
    read (gray n) full = on (gray n).length := by
  induction n
  · rfl
  rename_i n ih
  rw [← full_iff.mpr (show true = true ∧ (full : SetOf n) = full from ⟨rfl,rfl⟩),present,ih]
  rw [on,on,List.replicate_append_replicate,on]
  congr 1
  have := volume n
  have := volume (n+1)
  rw [Nat.pow_succ] at this
  omega

theorem reflected {x : SetOf n} (ne : x ≠ full) :
    Paired (read (gray n) x) := by
  induction n
  · exact absurd (funext fun i => Fin.elim0 i) ne
  rename_i n ih
  obtain ⟨b,y,rfl⟩ : ∃ b y, x = put b y := ⟨_,_,expand x⟩
  cases b
  · rw [missing]
    by_cases e : y = full
    · subst y
      rw [connected,on,List.reverse_replicate,List.replicate_append_replicate]
      exact (Paired.on (by omega)).seq (.gap .nil)
    exact ((ih e).seq (ih e).rev).seq (.gap .nil)
  have sub : y ≠ full := fun e => ne (full_iff.mpr ⟨rfl,e⟩)
  rw [present]
  refine (ih sub).seq (.on ?_)
  cases n
  · exact absurd (funext fun i => Fin.elim0 i) sub
  rw [Nat.pow_succ]
  omega

theorem grayOptimal (hn : 0 < n) :
    Selective 3 (close (gray n)) ∧ (close (gray n)).length = 2^n ∧
      (∀ w : Word n, Selective 3 w → (close (gray n)).length ≤ w.length) := by
  have len : (close (gray n)).length = 2^n := by simpa [close] using volume n
  refine ⟨⟨?_,?_⟩,len,fun w h => len.symm ▸ exponential h⟩
  · rw [close,seq,connected]
    apply oddLost
    have := volume n
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    rw [Nat.pow_succ] at this
    omega
  intro x ne
  rw [close,seq]
  exact (reflected ne).close.1

end Pinwheel.Collective.Colors
