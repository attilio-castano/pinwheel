import Pinwheel.Collective.PairsParts

/-! The forward differences of the tap cost are increasing.
Use a supporting line at the floor of the mean batch size. -/
namespace Pinwheel.Collective.Pairs

open Concept Crossing Classical

variable {G : Type} {d h j : Nat}

def rise (n : Nat) := 2+(n+2)*2^n

def peak (d h : Nat) := d/h + (if d%h = 0 then 0 else 1)

def minimum (d h : Nat) := h*debit (d/h)+d%h*rise (d/h)

def width (d h : Nat) := d*2+2^peak d h

def taps (d h : Nat) := minimum d h+2^peak d h

variable {m n : Nat} {x y : Fin h → Nat}

theorem total.le (a : ∀ i, x i ≤ y i) : total x ≤ total y := by
  unfold total
  induction List.finRange h
  · simp
  rename_i i l ih
  exact Nat.add_le_add (a i) ih

theorem total.const (c h : Nat) : total (fun _ : Fin h => c) = h*c := by
  suffices ∀ l : List (Fin h), (l.map (fun _ => c)).sum = l.length*c by
    simpa [total] using this (List.finRange h)
  intro l
  induction l
  · simp
  rename_i i l ih
  rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,ih,Nat.add_comm]

theorem total.add (x y : Fin h → Nat) : total (fun i => x i + y i) = total x + total y := by
  unfold total
  induction List.finRange h
  · simp
  rename_i i l ih
  simp only [List.map_cons,List.sum_cons,ih]
  omega

theorem total.mul (x : Fin h → Nat) (k : Nat) : total (fun i => x i * k) = total x * k := by
  unfold total
  induction List.finRange h
  · simp
  rename_i i l ih
  rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Nat.add_mul]

theorem step (n : Nat) : debit (n+1) = debit n + rise n := by
  simp only [debit,price,rise,Nat.pow_succ,Nat.succ_mul,← Nat.mul_assoc]
  omega

theorem rise.mono (le : n ≤ m) : rise n ≤ rise m := by
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_right le 2)
    (Nat.pow_le_pow_right (by decide) le)) 2

theorem tangent (m n : Nat) : debit m+n*rise m ≤ debit n+m*rise m := by
  rcases Nat.le_total m n with le|le
  · induction le
    · exact Nat.le_refl _
    rename_i t sub ih
    have := rise.mono sub
    rw [Nat.succ_mul,step]
    omega
  suffices ∀ k, n ≤ k → k ≤ m → debit k+n*rise m ≤ debit n+k*rise m from this _ le (Nat.le_refl _)
  intro k a
  induction a
  · exact fun _ => Nat.le_refl _
  rename_i k _ ih
  intro sub
  specialize ih (by omega)
  have := rise.mono (show k ≤ m by omega)
  rw [Nat.succ_mul,step]
  omega

theorem tight (yes : n = m ∨ n = m+1) : debit m+n*rise m = debit n+m*rise m := by
  rcases yes with rfl|rfl
  · rfl
  rw [Nat.succ_mul,step]
  omega

theorem line (p : Parts d h) :
    total (fun j => debit (d/h)+p.size j*rise (d/h)) = minimum d h+h*((d/h)*rise (d/h)) := by
  rw [total.add,total.const,total.mul,p.total_size,minimum]
  have eq := congrArg (fun n => n*rise (d/h)) (Nat.mod_add_div d h)
  simp only [Nat.add_mul,Nat.mul_assoc] at eq
  omega

theorem Parts.lower (p : Parts d h) : minimum d h ≤ total (fun j => debit (p.size j)) := by
  have le := total.le (fun j => tangent (d/h) (p.size j))
  rw [line,total.add,total.const] at le
  omega

theorem Parts.balanced (p : Parts d h)
    (ok : ∀ j, p.size j = d/h ∨ p.size j = d/h+1) :
    minimum d h = total (fun j => debit (p.size j)) := by
  have eq := congrArg total (funext (fun j => tight (ok j)))
  rw [line,total.add,total.const] at eq
  omega

theorem Parts.peak (p : Parts d h) (pos : 0 < h) : ∃ j, peak d h ≤ p.size j := by
  apply byContradiction
  intro no
  have less (j) : p.size j+1 ≤ Pairs.peak d h := Nat.lt_of_not_le fun le => no ⟨j,le⟩
  have le := total.le less
  rw [total.add,p.total_size,total.const,total.const,Nat.mul_one] at le
  have := Nat.mod_add_div d h
  unfold Pairs.peak at le
  split at le
  · rw [Nat.add_zero] at le; omega
  rw [Nat.mul_succ] at le
  omega

theorem lower {r : Nat → Context (Node d) G} {w t : Nat} (pos : 0 < h)
    (ok : Solves r h) (limit : Wired r h w t) : width d h ≤ w ∧ taps d h ≤ t := by
  obtain ⟨p,chosen⟩ := ok.parts
  obtain ⟨i,big⟩ := p.peak pos
  obtain ⟨col,wire⟩ := ok.bill limit chosen i
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) big
  have bound := p.lower
  unfold width taps
  omega

end Pinwheel.Collective.Pairs
