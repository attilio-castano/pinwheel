import Pinwheel.Collective.PairsModel

/-! List-based upper and lower bounds that use the same cost units. -/
namespace Pinwheel.Collective.Pairs

open Crossing Classical

variable {A B C : Type} {m n k : Nat} {p q : A → Prop}
def total {k : Nat} (f : Fin k → Nat) := ((List.finRange k).map f).sum

theorem fins (m : Nat) : Whole (Fin m) m :=
  ⟨List.finRange m,List.nodup_finRange _,List.length_finRange,List.mem_finRange⟩

theorem flags : Whole Bool 2 :=
  ⟨[true,false],by decide,rfl,by decide⟩

theorem capacity (many : Many p m) (few : Few p n) : m ≤ n := by
  obtain ⟨u,unique,small,l⟩ := many
  obtain ⟨v,large,r⟩ := few
  have le := unique.length_le_of_subset (l₂ := v) (fun {a} mem => r a (l a mem))
  omega

theorem implies (lo : Many p n) (sub : ∀ x, p x → q x) : Many q n := by
  obtain ⟨u,uniq,size,inside⟩ := lo
  exact ⟨u,uniq,size,fun x h => sub x (inside x h)⟩

theorem distinct (base : Whole B n) (f : B → A) (good : ∀ b, p (f b))
    (sep : ∀ ⦃a b⦄, f a = f b → a = b) : Many p n := by
  obtain ⟨u,uniq,rfl,_⟩ := base
  refine ⟨u.map f,image uniq (fun _ _ _ _ => @sep _ _),by simp,?_⟩
  intro v mem
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  exact good _

theorem cover (base : Whole B n) (f : B → A) (find : ∀ x, p x → ∃ b, f b = x) : Few p n := by
  obtain ⟨u,_,rfl,all⟩ := base
  refine ⟨u.map f,by simp,?_⟩
  intro v mem
  obtain ⟨b,rfl⟩ := find v mem
  exact List.mem_map.mpr ⟨b,all _,rfl⟩

theorem together (a : Many p m) (b : Many q n) (apart : ∀ x, p x → q x → False) :
    Many (fun x => p x ∨ q x) (m+n) := by
  obtain ⟨u,i,s,f⟩ := a
  obtain ⟨v,j,t,g⟩ := b
  refine ⟨u++v, List.nodup_append.mpr ⟨i,j,?_⟩,by rw [List.length_append]; omega,?_⟩
  · rintro x on _ mem rfl; exact apart x (f _ on) (g _ mem)
  intro x mem
  exact (List.mem_append.mp mem).imp (f _) (g _)

theorem combine (ps : Fin k → A → Prop) (w : Fin k → Nat)
    (each : ∀ i, Many (ps i) (w i)) (sep : ∀ i j x, ps i x → ps j x → i = j) :
    Many (fun x => ∃ i, ps i x) (total w) := by
  suffices ∀ l : List (Fin k), l.Nodup → Many (fun x => ∃ i ∈ l, ps i x) (l.map w).sum by
    simpa [total] using this _ (List.nodup_finRange k)
  intro l
  induction l
  · intro; exact ⟨[],List.nodup_nil,by simp,by simp⟩
  rename_i i l ih
  intro nd
  obtain ⟨out,uniq⟩ := List.nodup_cons.mp nd
  rw [List.map_cons,List.sum_cons]
  apply implies (together (each i) (ih uniq) ?_)
  · simp
  rintro x a ⟨j,mem,b⟩
  exact out ((sep i j x a b).symm ▸ mem)

theorem collect (ps : Fin k → A → Prop) (w : Fin k → Nat)
    (each : ∀ i, Few (ps i) (w i)) : Few (fun x => ∃ i, ps i x) (total w) := by
  suffices ∀ l : List (Fin k), Few (fun x => ∃ i ∈ l, ps i x) (l.map w).sum by
    simpa [total] using this (List.finRange k)
  intro l
  induction l
  · exact ⟨[],Nat.zero_le _,by simp⟩
  rename_i i l ih
  rw [List.map_cons,List.sum_cons]
  apply ((each i).add ih).imp
  simp

end Pinwheel.Collective.Pairs
