import Pinwheel.Collective.CancelPlan
import Pinwheel.Collective.CancelWinner

/-! Removing any mutually first pair commutes with the program. The full survivor interface reduces to the triples. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

variable [DecidableEq ι]

def trim (x y : ι) (xs : List ι) := (xs.filter (· != x)).filter (· != y)

theorem trims : j ∈ trim x y xs ↔ j ∈ xs ∧ j ≠ x ∧ j ≠ y := by
  simp [trim]
  grind

theorem less_set : trim x y xs ⊆ xs := by
  intro i a
  exact (trims.mp a).1

theorem swap (x y i j : ι) (xs : List ι) :
    trim x y (trim i j xs) = trim i j (trim x y xs) := by
  simp [trim,List.filter_filter,Bool.and_comm,Bool.and_left_comm]

theorem Small.remove (h : Small w xs) (d : couple w xs x y) :
    run w xs = run w (trim x y xs) := by
  induction w generalizing xs
  · have a := (h.restrict (ys:=[x,y]) (by simp [d.1,d.2.1])).short (by simp [d.2.2.1])
    simp at a
  rename_i u w ih
  rw [run,run]
  rcases h.split with q|⟨i,j,e⟩
  · rw [fixed q,fixed (Cancel.restrict q less_set)]
    exact ih (h.tail (List.Subset.refl _) q) (d.later (List.Subset.refl _) d.1 d.2.1 q)
  rcases e.apart d with m|⟨a,b,c,f⟩
  · have cut : quiet u (trim x y xs) := m.omit less_set (.inl (by simp [trims]))
    rw [fixed cut,m.remove]
    rfl
  have m := e.project (ys:=trim x y xs) less_set (trims.mpr ⟨e.a,a.symm,c.symm⟩)
    (trims.mpr ⟨e.b,b.symm,f.symm⟩)
  have q : quiet u (trim i j xs) := e.omit less_set (.inl (by simp [trims]))
  have pair := d.later less_set (trims.mpr ⟨d.1,a,b⟩) (trims.mpr ⟨d.2.1,c,f⟩) q
  have r := ih (h.tail less_set q) pair
  rw [show stage u xs = trim i j xs from e.remove,show stage u (trim x y xs) =
    trim i j (trim x y xs) from m.remove,swap i j]
  exact r

theorem trim_short (d : couple w xs x y) (nod : xs.Nodup) :
    (trim x y xs).length + 2 = xs.length := by
  rw [trim,←nod.erase_eq_filter,←(nod.erase x).erase_eq_filter]
  have b : y ∈ xs.erase x := (List.mem_erase_of_ne d.2.2.1.symm).mpr d.2.1
  have p := List.length_pos_of_mem b
  rw [List.length_erase_of_mem d.1] at p
  rw [List.length_erase_of_mem b,List.length_erase_of_mem d.1]
  omega

omit [DecidableEq ι] in
theorem same.sub (s : same w v xs) (sub : ys ⊆ xs) : same w v ys := by
  intro i j k d
  exact s i j k ⟨sub d.1,sub d.2.1,sub d.2.2.1,d.2.2.2⟩

omit [DecidableEq ι] in
theorem same.result (s : same w v xs) (h : Small w xs) (g : Small v xs) (nod : xs.Nodup) :
    run w xs = run v xs := by
  classical
  suffices ∀ n, ∀ ys ⊆ xs, ys.Nodup → ys.length ≤ n → run w ys = run v ys by
    exact this _ xs (List.Subset.refl _) nod (Nat.le_refl _)
  intro n
  induction n
  · intro ys _ _ len
    simp at len
    simp [len,none]
  rename_i n ih
  intro ys sub nd len
  have p := h.restrict sub
  have q := g.restrict sub
  by_cases short : ys.length ≤ 1
  · match ys with
    | [] => rw [none,none]
    | [i] => rw [p.singleton (by simp),q.singleton (by simp)]
    | _::_::_ => simp at short
  obtain ⟨i,j,d⟩ := p.pair nd (by omega)
  have e : couple v ys i j :=
    ⟨d.1,d.2.1,d.2.2.1,fun z a => (s.sub sub i j z a).mp (d.2.2.2 z a)⟩
  rw [p.remove d,q.remove e]
  have := trim_short d nd
  exact ih _ (List.Subset.trans less_set sub)
    (List.filter_sublist.nodup (List.filter_sublist.nodup nd)) (by omega)

end Pinwheel.Collective.Cancel
