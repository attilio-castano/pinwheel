import Pinwheel.Collective.ColorsBinary

/-! No room for PPR in a returning word of length at most two
above the minimum. Every pass then belongs to a full turn. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}
variable {A B C P : Flag n} {α β γ ρ : Bool}

def Tight (k : Nat) (u : List Bool) :=
  Returns k u ∧ u.length ≤ (k+1)*laps k 0 u + 2

theorem Tight.exact (hk : 3 ≤ k) (h : Tight k u) :
    u.count true = (k+1)*laps k 0 u := by
  generalize len : u.length = m
  induction m using Nat.strongRecOn generalizing u
  rename_i m ih
  rcases Returns.first hk h.1 with rfl | ⟨v,ok,rfl | rfl | rfl⟩
  · simp [laps]
  · have size := h.2
    simp [laps] at size len ⊢
    exact ih v.length (by omega) ⟨ok,by omega⟩ rfl
  · have size := h.2
    change v.length+3 ≤ (k+1)*(2/(k+1)+laps k 0 v)+2 at size
    rw [Nat.div_eq_of_lt (by omega),Nat.zero_add] at size
    have := lap_bound k 0 v
    omega
  have size := h.2
  rw [List.length_append,on,List.length_replicate] at len
  rw [lap,Nat.mul_succ] at size ⊢
  rw [List.length_append,on,List.length_replicate] at size
  have eq := ih v.length (by omega) ⟨ok,by omega⟩ rfl
  rw [List.count_append,eq,on,List.count_replicate]
  simp; omega

theorem hitsOrdered (s : sub x y) (w : Word n) :
    hits w x ≤ hits w y ∧ (hits w x = hits w y → read w x = read w y) := by
  induction w
  · exact ⟨Nat.le_refl _,fun _ => rfl⟩
  rename_i g w ih
  have eq : unite x y = y := by
    funext t
    have := s t
    simp [unite]; grind
  have ord := g.property x y
  rw [eq] at ord
  obtain ⟨le,strict⟩ := ih
  rw [hit_cons,hit_cons]
  change _ ∧ (_ → g.val x :: read w x = g.val y :: read w y)
  cases l : g.val x <;> cases r : g.val y <;>
    simp [l,r] at ord ⊢ <;> first | omega | exact ⟨le,strict⟩

theorem delayMin (w : Word n) (x y : SetOf n) :
    delay (read w (unite x y)) = min (delay (read w x)) (delay (read w y)) := by
  induction w
  · rfl
  rename_i g w ih
  change delay (g.val (unite x y) :: read w (unite x y)) =
    min (delay (g.val x :: read w x)) (delay (g.val y :: read w y))
  rw [g.property]
  cases g.val x <;> cases g.val y <;> simp [delay,ih] <;> omega

def Exact (k d : Nat) (F : SetOf n → Bool) (w : Word n) :=
  ∀ x, Charged k (if F x then d else 0) (read w x)

theorem Exact.packed (hk : 3 ≤ k) (ex : Exact k d F w)
    (len : w.length ≤ (k+1)*d+2) (win : F x = true) :
    Packed k (read w x) ∧ hits w x = (k+1)*d := by
  have row := ex x
  rw [if_pos win] at row
  have tight : Tight k (read w x) := ⟨row.1,by rw [width,row.2]; exact len⟩
  exact ⟨⟨row.1.seq (rotates hk),tight.2⟩,(tight.exact hk).trans (by rw [row.2])⟩

end Pinwheel.Collective.Colors
