import Pinwheel.Collective.FlowOwners

/-! One OR can always be forced by fixing at most one further owner.
Find a transcript that leaves a whole subproduct of private inputs open. -/
namespace Pinwheel.Collective.Flow.Question

open Duplex

variable {I V : Type} {g : List I} {x : I → V} {n : Nat} {h : List Bool}
  {q : Plan I V}
  {s r : List I} {y z : I → V} {Y : Type}

def Match (s : List I) (x y : I → V) := ∀ i ∈ s, x i = y i

theorem Match.refl (s : List I) (x : I → V) : Match s x x := by
  exact fun _ _ => rfl

theorem Match.trans (a : Match s x y) (b : Match s y z) : Match s x z := by
  exact fun i m => (a i m).trans (b i m)

theorem Match.right (a : Match (r++s) x y) : Match s x y := by
  exact fun i m => a i (List.mem_append_right _ m)

theorem fix_one (g s : List I) (q : Plan I V) (x : I → V) (h : List Bool) :
    ∃ r y, r.length ≤ 1 ∧ Match s x y ∧
      ∀ z, Match (r ++ s) y z → ask g q z h = ask g q y h := by
  by_cases e : ∃ y, Match s x y ∧ ask g q y h = true
  · obtain ⟨y,m,k⟩ := e
    obtain ⟨i,pos,v⟩ := pulse.mp k
    refine ⟨[i],y,Nat.le_refl 1,m,fun z hz => ?_⟩
    rw [k,pulse]
    exact ⟨i,pos,(hz i (by simp)) ▸ v⟩
  refine ⟨[],x,Nat.zero_le _,.refl _ _,fun z hz => ?_⟩
  have a : ask g q x h = false := Bool.eq_false_iff.mpr fun k => e ⟨_,.refl _ _,k⟩
  rw [a]
  exact Bool.eq_false_iff.mpr fun k => e ⟨z,hz,k⟩

theorem fix_path (g s : List I) (q : Plan I V) (x : I → V) (h : List Bool) (n : Nat) :
    ∃ r y, r.length ≤ n ∧ Match s x y ∧
      ∀ z, Match (r ++ s) y z → path g q z h n = path g q y h n := by
  induction n generalizing s x h
  · exact ⟨[],x,Nat.le_refl _,.refl _ _,fun _ _ => rfl⟩
  rename_i n ih
  obtain ⟨l,y,a,b,c⟩ := fix_one g s q x h
  obtain ⟨r,v,d,e,f⟩ := ih (l++s) y (h++[ask g q y h])
  refine ⟨r++l,v,by rw [List.length_append]; omega,b.trans e.right,fun z m => ?_⟩
  rw [List.append_assoc] at m
  rw [path,path,c z (e.trans m.right),c v e]
  exact f z m

theorem stable (x : I → V) (g : List I) (q : Plan I V) (n : Nat) :
    ∃ r y, r.length ≤ n ∧ ∀ z, Match r y z →
      path g q z [] n = path g q y [] n := by
  obtain ⟨r,y,a,_,k⟩ := fix_path g [] q x [] n
  exact ⟨_,_,a,by simpa using k⟩

theorem Heard.constant {f : (I → V) → Y} (a : Heard g n f) (x : I → V) :
    ∃ r y, r.length ≤ n ∧ ∀ z, Match r y z → f z = f y := by
  obtain ⟨q,read,k⟩ := a
  obtain ⟨r,y,b,c⟩ := stable x g q n
  exact ⟨r,y,b,fun z m => by rw [←k,←k y,c z m]⟩

theorem Distributed.independent {f : (I → V) → I → Y} (a : Distributed g n f) (x : I → V) :
    ∃ r y, r.length ≤ n ∧ ∀ z, Match r y z → ∀ i, y i = z i → f z i = f y i := by
  obtain ⟨q,read,k⟩ := a
  obtain ⟨r,y,b,c⟩ := stable x g q n
  exact ⟨r,y,b,fun z m i e => by rw [←k,←k y,c z m,e]⟩

end Pinwheel.Collective.Flow.Question
