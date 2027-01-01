import Pinwheel.Collective.RadixDepth

/-! The exact equivalence for both private clocks, including arbitrary initial losers. -/
namespace Pinwheel.Collective.Radix

open Inhibit

variable {ι : Type} {g : Group ι} {s : States ι} {i : ι} {o : ι → Bool}
  {xs ys : List (ι → Bool)} {k n x y t : Nat}
  {a b : Bool} {u v : List Bool}
  {zs : List (ι → Bool)} {j : ι}

theorem Timed.same (e : Timed xs ys) : Winners xs ys := by
  intro g s h i hi
  have c := e.2 g s h i hi
  have len := e.1
  have a := balance g s xs i
  have b := balance g s ys i
  have le : (muted ((run g s xs).finish i)).toNat = (muted ((run g s ys).finish i)).toNat := by omega
  unfold Live
  cases p : muted ((run g s xs).finish i) <;> cases q : muted ((run g s ys).finish i) <;>
    simp [p,q] at le ⊢

theorem probes (e : Winners xs ys)
    (g : Group ι) (s : States ι) (h : Active g s) :
    ∃ j ∈ g, Live s j ∧ score xs j = best g s xs ∧ score ys j = best g s ys := by
  obtain ⟨j,hj,b⟩ := h.finish xs
  obtain ⟨a,x⟩ := (tied h hj).mp b
  exact ⟨j,hj,a,x,((tied h hj).mp ((e g s h j hj).mp b)).2⟩

theorem Timed.check (e : Timed xs ys) (i j : ι) (lt : score xs i ≤ score xs j) :
    width xs i j = width ys i j := by
  have h : Active [i,j] initial := ⟨i,by simp,rfl⟩
  have a : j ∈ [i,j] := by simp
  have b : i ∈ [i,j] := by simp
  have u := (duel xs i j).mpr lt
  have v := (e.same [i,j] _ h j a).mp u
  have c := (e.2 [i,j] _ h i b).2
  rw [xor_time h b rfl,xor_time h b rfl,← ((tied h a).mp u).2,← ((tied h a).mp v).2] at c
  exact c

theorem classify_timed : Timed xs ys ↔
    xs.length = ys.length ∧ Winners xs ys ∧ ∀ i j, width xs i j = width ys i j := by
  constructor
  · intro e
    refine ⟨e.1,e.same,fun i j => ?_⟩
    rcases Nat.le_total (score xs i) (score xs j) with h|h
    · exact e.check i j h
    · rw [symmetric,symmetric ys,e.check j i h]
  rintro ⟨len,e,eq⟩
  refine ⟨len,?_⟩
  intro g s h i hi
  have pay : (run g s xs).detectorHits i = (run g s ys).detectorHits i := by
    by_cases z : Live s i
    · obtain ⟨j,_,_,x,y⟩ := probes e g s h
      rw [xor_time h hi z,xor_time h hi z,← x,← y]
      exact eq i j
    · rw [suppressed h hi z,suppressed h hi z,len]
  refine ⟨?_,pay⟩
  have met := e g s h i hi
  unfold Live at met
  have pin : muted ((run g s xs).finish i) = muted ((run g s ys).finish i) := by
    simpa using met
  have a := balance g s xs i
  have b := balance g s ys i
  rw [pin] at a
  omega

theorem Timed.substitute {ws : Contest ι} (e : Timed xs ys) (h : Timed zs ws) :
    Timed (xs++zs) (ys++ws) := by
  rw [classify_timed] at e h ⊢
  refine ⟨by simp [e.1,h.1],Radix.substitute e.2.1 h.2.1,?_⟩
  intro i j
  simp only [append,← zero,e.2.2,h.2.2,h.1]

end Pinwheel.Collective.Radix
