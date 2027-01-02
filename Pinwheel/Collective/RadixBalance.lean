import Pinwheel.Collective.RadixXor

/-! Each offer transfers one charge and records any change of eligibility. -/
namespace Pinwheel.Collective.Radix

open Inhibit

variable {ι : Type} {g : Group ι} {s : States ι} {i : ι} {o : ι → Bool}
  {xs ys : List (ι → Bool)} {k n x y t : Nat}
  {a b : Bool} {u v : List Bool}

theorem balance (g : Group ι) (s : States ι) (xs : List (ι → Bool)) (i : ι) :
    (run g s xs).relayHits i + (run g s xs).detectorHits i + (muted (s i)).toNat =
      xs.length + (muted ((run g s xs).finish i)).toNat := by
  induction xs generalizing s
  · simp [run,play]
  rename_i o xs ih
  specialize ih (next g (offer o) s)
  simp only [run,List.map_cons,play,creditR,creditD,listens,List.length_cons] at *
  change (true && !muted (s i)).toNat + _ + _ + _ = _
  cases muted (s i) <;> simp <;> omega

theorem suppressed (h : Active g s) (hi : i ∈ g) (lost : ¬ Live s i) :
    (run g s xs).detectorHits i = xs.length := by
  induction xs generalizing s
  · rfl
  rename_i o xs ih
  have off : ¬ Live (rest g s o) i := fun v => lost ((keep h hi).mp v).1
  specialize ih (h.step o) off
  change (muted (rest g s o i)).toNat + _ = _
  change _ + (run g (rest g s o) xs).detectorHits i = xs.length + 1
  rw [ih]
  unfold Live at off
  cases e : muted (rest g s o i) <;> simp [e,Nat.add_comm] at off ⊢

theorem score_cons (o : ι → Bool) (xs : List (ι → Bool)) (i : ι) :
    score (o::xs) i = 2^xs.length*(o i).toNat + score xs i := by
  simp [score,read,value]

theorem best_cons (g : Group ι) (s : States ι) (o : ι → Bool) (xs : List (ι → Bool)) :
    best g s (o::xs) = 2^xs.length*(top g s o).toNat + best g (rest g s o) xs := by
  simp [best,answers,value,size]

theorem xor_time (h : Active g s) (hi : i ∈ g) (live : Live s i) :
    (run g s xs).detectorHits i = bits (score xs i ^^^ best g s xs) := by
  induction xs generalizing s
  · simp [bits,score,read,value,best,run,play]
  rename_i o xs ih
  rw [score_cons,best_cons]
  change (muted (rest g s o i)).toNat + (run g (rest g s o) xs).detectorHits i = _
  have hx : score xs i < 2^xs.length := by simpa [score,read] using fits (read xs i)
  have hy : best g (rest g s o) xs < 2^xs.length := by simpa [best,size] using fits (run g (rest g s o) xs).words
  by_cases e : o i = top g s o
  · have kept := (keep h hi).mpr ⟨live,e⟩
    rw [ih (h.step o) kept,e]
    unfold Live at kept
    cases top g s o <;> simp [kept,shared hx hy]
  · have lose : ¬ Live (rest g s o) i := fun v => e ((keep h hi).mp v).2
    rw [suppressed (h.step o) hi lose]
    have m : muted (rest g s o i) = true := by simpa [Live] using lose
    have le := head_le (o:=o) hi live
    cases p : o i <;> cases q : top g s o <;> simp [p,q,m,loss_size hx hy,Nat.add_comm 1] at le e ⊢

theorem lost_price (h : Active g s) (hi : i ∈ g) (live : Live s i) :
    (run g s xs).relayHits i + (run g s xs).detectorHits i =
      xs.length + (if score xs i = best g s xs then 0 else 1) := by
  have e := balance g s xs i
  have a := tied (xs:=xs) h hi
  unfold Live at live a
  rw [live,Bool.toNat_false,Nat.add_zero] at e
  rw [e]
  cases b : muted ((run g s xs).finish i) <;> simp [b,live] at a ⊢ <;> simp [a]

theorem supported (h : Active g s) (xs : List (ι → Bool)) (flag : ι → Bool) :
    top g (run g s xs).finish flag = true ↔
      ∃ i ∈ g, Live s i ∧ score xs i = best g s xs ∧ flag i = true := by
  rw [one_iff]
  apply exists_congr
  intro i
  by_cases hi : i ∈ g
  · rw [tied h hi,and_assoc]
  · simp [hi]

end Pinwheel.Collective.Radix
