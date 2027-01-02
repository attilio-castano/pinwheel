import Pinwheel.Collective.ColorsSaturation

/-! With only two surplus flags any two winning offers must have
the same entire trace. This excludes a triangle of losing offers. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}
variable {A B C P : Flag n} {α β γ ρ : Bool}

theorem Exact.turn (ex : Exact k d F w) (win : F x = true) : turns k w x = d := by
  exact (ex x).2.trans (if_pos win)

theorem Exact.dry (ex : Exact k d F w) (loss : F x = false) : Quiet k (read w x) := by
  have a := ex x
  rw [loss] at a
  exact a

theorem Exact.trace (hk : 3 ≤ k) (ex : Exact k d F w)
    (len : w.length ≤ (k+1)*d+2) (hi : F full = true) (win : F x = true) :
    read w x = read w full := by
  have s : sub x full := fun _ _ => rfl
  exact (hitsOrdered s w).2 ((ex.packed hk len win).2.trans (ex.packed hk len hi).2.symm)

theorem Exact.early (hd : 0 < d) (ex : Exact k d F w) (win : F (unite x y) = true)
    (loss : F y = false) : true ∈ read w x := by
  apply Classical.byContradiction
  intro no
  have eq := ex.turn win
  unfold turns at eq
  rw [invisible no,(ex.dry loss).2] at eq
  omega

theorem Exact.unequal (hk : 3 ≤ k) (hd : 0 < d) (ex : Exact k d F w)
    (len : w.length ≤ (k+1)*d+2) (a : F x = false) (b : F y = false)
    (win : F (unite x y) = true) : delay (read w x) ≠ delay (read w y) := by
  intro eq
  have u := firstRise (ex.early hd win b)
  have v := firstRise (ex.early hd (show F (unite y x) = true by rwa [unites]) a)
  rw [eq] at u
  have left := (ex.dry a).around hk u.2
  have right := (ex.dry b).around hk v.2
  have pos : 0 < laps k 0 (read w (unite x y)) := by rw [← turns,ex.turn win]; exact hd
  have yes := continuity hk (ex.packed hk len win).1 (Or.inr pos)
    (p := delay (read w y)) (by simp [pulseUnion,u.1,v.1]) (by simp [pulseUnion,v.2])
  rw [pulseUnion] at yes
  unfold Rise at u v
  grind

theorem Exact.triangleWidth (hk : 3 ≤ k) (hd : 0 < d) (ex : Exact k d F w)
    (hi : F full = true) (t : Triangle F) : (k+1)*d + 3 ≤ w.length := by
  apply Nat.le_of_not_lt
  intro lt
  have len : w.length ≤ (k+1)*d+2 := by omega
  obtain ⟨i,j,l,a,b,c,ij,il,jl⟩ := t
  have p := ex.unequal hk hd len a b ij
  have q := ex.unequal hk hd len a c il
  have r := ex.unequal hk hd len b c jl
  have x := congrArg delay (ex.trace hk len hi ij)
  have y := congrArg delay (ex.trace hk len hi il)
  have z := congrArg delay (ex.trace hk len hi jl)
  rw [delayMin] at x y z
  omega

theorem Quiet.endOff (hk : 3 ≤ k) (h : Quiet k u) : pulse u u.length = false := by
  generalize size : u.length = m
  induction m using Nat.strongRecOn generalizing u
  rename_i m ih
  cases u
  · subst m; rfl
  rename_i b v
  cases b
  · subst m
    rw [List.length_cons,shiftOne]
    exact ih v.length (by simp) (Quiet.after (u := []) hk h) rfl
  obtain ⟨z,rfl⟩ := Quiet.next hk h
  subst m
  rw [List.length_cons,List.length_cons,List.length_cons,shiftThree]
  exact ih z.length (by simp; omega) (Quiet.after (u := [true,true]) hk h) rfl

def Single (F : SetOf n → Bool) := ∀ x y, F (unite x y) = (F x || F y)

theorem Exact.minimum (ex : Exact k d F w) (hi : F full = true) : (k+1)*d ≤ w.length := by
  have le := lap_bound k 0 (read w full)
  rwa [← turns,ex.turn hi,width,Nat.zero_add] at le

theorem Exact.lastFlag (hk : 3 ≤ k) (hd : 0 < d) (ex : Exact k d F w)
    (len : w.length = (k+1)*d) (x : SetOf n) : pulse (read w x) w.length = F x := by
  cases h : F x
  · simpa using (ex.dry h).endOff hk
  have packed := (ex.packed hk (by omega) h).1
  have fee := ex.turn h
  unfold turns at fee
  have eq := packed.tight hk (by rw [width,fee,len]; omega)
  rw [eq,signalRun,fee,len]
  have := enough hk hd
  omega

theorem Exact.dualWidth (hk : 3 ≤ k) (hd : 0 < d) (ex : Exact k d F w)
    (hi : F full = true) (no : ¬Single F) : (k+1)*d + 1 ≤ w.length := by
  apply Nat.le_of_not_lt
  intro lt
  have := ex.minimum hi
  apply no
  intro x y
  have key := pulseUnion w x y w.length
  simpa only [ex.lastFlag hk hd (by omega)] using key

end Pinwheel.Collective.Colors
