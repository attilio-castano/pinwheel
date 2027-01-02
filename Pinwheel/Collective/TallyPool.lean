import Pinwheel.Collective.TallyScan

/-! Every party may contribute either bit of a slot. Expansion is local and preserves union. -/
namespace Pinwheel.Collective.Tally

open Histogram

variable {I : Type} {w : List Mask} {xs : List Slot} {x : Slot} {votes : I → Slot}
variable {lists : I → List Slot} {u v : List Bool} {a b : I → List Bool} {i : Nat}

def Present (x : Slot) (votes : I → Slot) :=
  (x.1 = true ↔ ∃ m, (votes m).1 = true) ∧ (x.2 = true ↔ ∃ m, (votes m).2 = true)

inductive Joint : List Slot → (I → List Slot) → Prop
  | nil : Joint [] (fun _ => [])
  | cons {x : Slot} {votes : I → Slot} {xs : List Slot} {lists : I → List Slot} :
      Present x votes → Joint xs lists → Joint (x::xs) (fun m => votes m :: lists m)

inductive Overlay : List Bool → (I → List Bool) → Prop
  | nil : Overlay [] (fun _ => [])
  | cons {u : List Bool} {a : I → List Bool} {t : Bool} {bits : I → Bool} : (t = true ↔ ∃ m, bits m = true) → Overlay u a →
      Overlay (t::u) (fun m => bits m :: a m)

def expand (w : List Mask) (x : Slot) := w.map (select x) ++ [false]
def payload (w : List Mask) (xs : List Slot) := xs.flatMap (expand w)

theorem Overlay.append (l : Overlay u a) (r : Overlay v b) :
    Overlay (u++v) (fun m => a m ++ b m) := by
  induction l
  · exact r
  rename_i bits _ ih
  exact .cons bits ih

theorem Overlay.length (l : Overlay u a) (m : I) : (a m).length = u.length := by
  induction l
  · rfl
  rename_i ih
  simpa using ih

theorem Overlay.get (l : Overlay u a) (hi : i < u.length) :
    u[i] = true ↔ ∃ m, (a m)[i]'(by rw [l.length]; exact hi) = true := by
  induction l generalizing i
  · simp at hi
  rename_i bits _ ih
  cases i
  · exact bits
  rename_i i
  exact ih (by simpa using hi : i < _)

theorem Present.selects (q : Present x votes) (b : Mask) :
    select x b = true ↔ ∃ m, select (votes m) b = true := by
  obtain ⟨one,two⟩ := q
  simp only [select,Bool.or_eq_true,Bool.and_eq_true,one,two]
  grind

theorem Present.word (q : Present x votes) (w : List Mask) :
    Overlay (expand w x) (fun m => expand w (votes m)) := by
  induction w
  · exact .cons (bits := fun _ => false) (by simp) .nil
  rename_i b w ih
  exact .cons (bits := fun m => select (votes m) b) (q.selects b) ih

theorem Joint.expandAll (q : Joint xs lists) (w : List Mask) :
    Overlay (payload w xs) (fun m => payload w (lists m)) := by
  induction q
  · exact .nil
  rename_i head _ ih
  exact (head.word w).append ih

theorem width (w : List Mask) (xs : List Slot) :
    (payload w xs).length = (w.length+1)*xs.length := by
  unfold payload
  induction xs
  · simp
  rename_i x xs ih
  rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
  simp [expand,Nat.add_comm]

end Pinwheel.Collective.Tally
