import Pinwheel.Collective.VolunteerRates
import Pinwheel.Collective.VolunteerTarget

/-! On the second schedule two prices suffice. The first forces density on
rank four. The second captures how many neighboring addresses remain free. -/
namespace Pinwheel.Collective.Volunteer

open Stars Subscription

variable {u r k d a b c n m s t : Nat} {w xs ys : List Nat} {x y z : Name}
  {l : Family} {f : Name → Bool} {alt : Name → Name} {j : Int}
  {rs ts : List (Row n)} {p q : Arc} {v : Int → Nat}

def fullPrice (i : Int) := if i = 4 then 261 else 378

def mixedPrice (i : Int) := if i = 4 then 9 else 8

theorem costs : Rates target 4 4 9 8 mixedPrice := by
  constructor
  · simp [target,Proper]
  · simp [target,Larger]
  · decide
  · decide
  · exact min_eight
  · exact max_nine
  · have h : ∀ i : Fin 6, trimmed 4 mixedPrice i.val * number target i.val ≤ 8*261 := by
      decide +kernel
    intro i e
    exact h ⟨i,Nat.lt_succ_of_le e⟩
  have h : ∀ i : Fin 6, mixedPrice i.val * number target i.val ≤ 9*378 := by
    decide +kernel
  intro i e
  exact h ⟨i,Nat.lt_succ_of_le e⟩

theorem base_fee : Bound target fullPrice (261 * 378) := by
  have h : ∀ i : Fin 6, fullPrice i.val * number target i.val ≤ 261*378 := by
    decide +kernel
  intro i e
  exact h ⟨i,Nat.lt_succ_of_le e⟩

theorem full_bill (l : Family) : total fullPrice l + 117 * (enrolledAt l 4).length = 378 * l.length := by
  induction l
  · rfl
  rename_i x l ih
  by_cases e : rank x = 4 <;> simp [enrolledAt,total,fullPrice,e] at * <;> omega

theorem mixed_bill (l : Family) : total mixedPrice l = 8 * l.length + (enrolledAt l 4).length := by
  induction l
  · rfl
  rename_i x l ih
  by_cases e : rank x = 4 <;> simp [enrolledAt,total,mixedPrice,e] at * <;> omega

theorem elsewhere (l : Family) (f : Name → Bool) :
    (l.filter f).length + (enrolledAt l 4).length ≤ l.length + (signed l f 4).length := by
  induction l
  · exact Nat.le_refl _
  rename_i x l ih
  by_cases e : rank x = 4 <;> cases t : f x <;> simp [signed,enrolledAt,e,t] at * <;> omega

theorem smaller (h : Inside target l) (z : l.Nodup) (a : Antichain l)
    (p : Valid target 4 l f alt) (q : 360 < l.length) :
    8 * l.length + (l.filter f).length ≤ 3115 := by
  have b := weighted costs.proper h z a base_fee
  have m := costs.charge h z a p
  rw [mixed_bill] at m
  change _ ≤ 9 * 378 at m
  have w := elsewhere l f
  have r := full_bill l
  have c : l.length ≤ (enrolledAt l 4).length + 37 := by omega
  omega

end Pinwheel.Collective.Volunteer
