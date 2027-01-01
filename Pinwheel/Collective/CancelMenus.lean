import Pinwheel.Collective.CancelSerial

/-! The product of all row factorials injects into parity policies on n members. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

variable [DecidableEq ι]

open Rounds (fact)
open Pointer (permute choices positive)

def menus : Nat → Nat
  | 0 => 1
  | k+1 => fact k * menus k

def serial : (xs : List ι) → Fin (menus xs.length) → List (Action ι)
  | [],_ => []
  | x::xs,id =>
    let d := choices (n:=menus xs.length) (positive xs.length) id
    sweep x (ranking xs d.1) ++ serial xs d.2

theorem built (nod : xs.Nodup) (id : Fin (menus xs.length)) :
    basic xs (serial xs id) ∧ fullSet (serial xs id) xs := by
  induction xs
  · simp [serial,basic,fullSet]
  rename_i x xs ih
  obtain ⟨fresh,d⟩ := List.nodup_cons.mp nod
  let z := choices (n:=menus xs.length) (positive xs.length) id
  obtain ⟨b,f⟩ := ih d z.2
  have p := ranking_perm d z.1
  exact ⟨(basic.sweep fresh p.subset).concat
    (b.more (List.subset_cons_of_subset x (List.Subset.refl _))),f.sweep fresh p⟩

theorem available (nod : xs.Nodup) (id : Fin (menus xs.length)) :
    duels (serial xs id) ∧ Small (serial xs id) xs := by
  obtain ⟨b,f⟩ := built nod id
  exact ⟨b.dual,b.small f⟩

theorem separateRows (nod : xs.Nodup) {a b : Fin (menus xs.length)}
    (p : same (serial xs a) (serial xs b) xs) : a = b := by
  induction xs
  · apply Fin.ext
    have ha : a.val < 1 := a.isLt
    have hb : b.val < 1 := b.isLt
    omega
  rename_i x xs ih
  obtain ⟨fresh,d⟩ := List.nodup_cons.mp nod
  let i := choices (n:=menus xs.length) (positive xs.length) a
  let j := choices (n:=menus xs.length) (positive xs.length) b
  apply Pointer.separate (n:=menus xs.length) (positive xs.length)
  · apply ranking_inj d
    exact outer (List.nodup_cons.mpr ⟨fresh,d⟩) (ranking_perm d i.1) (ranking_perm d j.1)
      (w:=serial xs i.2) (v:=serial xs j.2) p
  apply ih d
  exact inner fresh (ranking_perm d i.1) (ranking_perm d j.1) p

end Pinwheel.Collective.Cancel
