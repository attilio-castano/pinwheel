import Pinwheel.Collective.OptionsCodes

/-! Bob resolves a prefix of complete windows and the beginning
of the last. His reply is either an answer or the missing suffix. -/
namespace Pinwheel.Collective.Options

open Classical Crossing
open Formula (Offer Table usable available)

variable {n k h m : Nat} {a b : Offer m} {s : Bool}

noncomputable def reply (u : Front n k h m) (y : Table (n+1) (k+h) m) : Back n h m :=
  let j := earliest (fun i : Fin n => ∀ b, usable m (restore (u.1 i b)) (y i.castSucc b))
  if lt : j < n then .inl (some ⟨j,lt⟩)
  else if ∀ b, usable m (restore (u.2 b)) (y (Fin.last n) (b.castAdd h))
       then .inr (tail k h y) else .inl none

noncomputable def finish (k : Nat) (v : Back n h m) (x : Table (n+1) (k+h) m) : Nat :=
  match v with
  | .inl (some j) => j.val
  | .inl none => n+1
  | .inr w => if ∀ b, usable m (x (Fin.last n) (b.natAdd k)) (restore (w b)) then n else n+1

variable {x y : Table (n+1) (k+h) m}

theorem rowSplit (f : Fin (k+h) → Prop) : (∀ b, f b) ↔
    (∀ b : Fin k, f (b.castAdd h)) ∧ (∀ b : Fin h, f (b.natAdd k)) := by
  exact ⟨fun all => ⟨fun _ => all _,fun _ => all _⟩,fun pair => Fin.addCases pair.1 pair.2⟩

theorem solution (x y : Table (n+1) (k+h) m) :
    finish k (reply (front k h x) y) x = date x y := by
  rw [date,earliest.last]
  simp only [front,reply,compress.left]
  rw [rowSplit (k := k) (h := h) (fun b => usable m (x (Fin.last n) b) (y (Fin.last n) b))]
  split
  · rfl
  split <;> simp_all [finish,tail,compress.right] <;> grind

def fallback : Back n h m → Nat
  | .inl (some j) => j.val
  | _ => n+1

noncomputable def answer (k : Nat) (v : Back n h m) : Talk (Table (n+1) (k+h) m) Nat :=
  .ask true (fun x => decide (finish k v x = n))
    (.endAt (fun _ => fallback v) (fun _ => fallback v))
    (.endAt (fun _ => n) (fun _ => n))

theorem answer.read (v : Back n h m) (x y : Table (n+1) (k+h) m) :
    (answer k v).run x y = (finish k v x,finish k v x) := by
  simp only [answer,Talk.run,if_true,decide_eq_true_eq]
  rcases v with (_|j)|w
  · simp [finish,fallback]
  · simp [finish,fallback,Nat.ne_of_lt j.isLt]
  simp only [finish,fallback]
  split <;> simp

end Pinwheel.Collective.Options
