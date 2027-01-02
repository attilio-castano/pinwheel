import Pinwheel.Collective.FlowMetersMemory

/-! Boundary witnesses for a bank with no scalar sum and no access to contact times. -/
namespace Pinwheel.Collective.Flow.Bank

open Duplex
open Cover (yesA yesB exclusive)

variable {ι α : Type} {g : List ι} {p q : States ι} {i : ι}
    {s t : Phase} {a b : Pair} {w v : List Pair}
open Counters (Test alone yes_a yes_b alone_cons log)
variable {j r : Test ι Empty} {l : List (Test ι Empty)}
variable {u r' : List (Test ι Empty)} {k : ι}

def lastAt (i : ι) (s : Phase) (l : List (Test ι Empty)) (w : List Pair) :=
  Cover.finish i s (log l w)

def Solves (g : List ι) (l : List (Test ι Empty)) :=
  ∀ ⦃w v⦄, List.length w = l.length → List.length v = l.length →
    (∀ i ∈ g, lastAt i .live l w = lastAt i .live l v) → alone w → alone v

def steady (l : List (Test ι Empty)) (a : Pair) := List.replicate l.length a

def path (u : List (Test ι Empty)) (a b : Pair) (l : List (Test ι Empty)) (c : Pair) :=
  steady u a ++ b :: steady l c

def noA (i : ι) (l : List (Test ι Empty)) := ∀ j ∈ l, (j.drop i).left = false
def noB (i : ι) (l : List (Test ι Empty)) := ∀ j ∈ l, (j.drop i).right = false

def Boundaries (g : List ι) (l : List (Test ι Empty)) :=
  ∀ ⦃u j r⦄, l = u ++ j::r →
    (∃ i ∈ g, noB i u ∧ (j.drop i).left = true ∧ noA i r) ∧
    (∃ i ∈ g, noA i u ∧ j.drop i = yesB ∧ noB i r)

theorem step :
    lastAt i s (j::l) (a::w) = lastAt i (update s a full (j.drop i)) l w := by
  rfl

theorem across {c : Pair} :
    lastAt i s (u ++ j::l) (path u a b l c) =
      lastAt i (update (lastAt i s u (steady u a)) b full (j.drop i)) l (steady l c) := by
  induction u generalizing s
  · rfl
  rename_i k u ih
  simp only [steady,path,List.length_cons,List.replicate_succ,List.cons_append,step]
  exact ih

theorem afterA :
    lastAt i .a4 l (steady l yesA) = .a4 := by
  induction l
  · rfl
  rename_i j l ih
  exact ih

theorem firstA :
    (noA i l ∧ lastAt i .live l (steady l yesA) = .live) ∨
    lastAt i .live l (steady l yesA) = .a4 := by
  induction l
  · exact Or.inl ⟨by simp [noA],rfl⟩
  rename_i j l ih
  simp only [steady,List.length_cons,List.replicate_succ,step]
  by_cases e : (j.drop i).left = true
  · right; simpa [yesA,update,e,steady] using afterA (i:=i) (l:=l)
  simp [noA,yesA,update,e,steady] at *
  exact ih

theorem afterB :
    lastAt i .b6 l (steady l yesB) = .b6 := by
  induction l
  · rfl
  rename_i j l ih
  exact ih

theorem firstB :
    (noB i l ∧ lastAt i .live l (steady l yesB) = .live) ∨
    lastAt i .live l (steady l yesB) = .b6 := by
  induction l
  · exact Or.inl ⟨by simp [noB],rfl⟩
  rename_i j l ih
  simp only [steady,List.length_cons,List.replicate_succ,step]
  by_cases e : (j.drop i).right = true
  · right; simpa [yesB,update,e,steady] using afterB (i:=i) (l:=l)
  simp [noB,yesB,update,e,steady] at *
  exact ih

theorem removeA
    (diff : lastAt i .live (u ++ j::l) (path u yesB yesA l yesA) ≠
            lastAt i .live (u ++ j::l) (path u yesB empty l yesA)) :
    noB i u ∧ (j.drop i).left = true ∧ noA i l := by
  rw [across,across] at diff
  rcases firstB (i:=i) (l:=u) with ⟨e,b⟩|b
  · rw [b] at diff
    have h : (j.drop i).left = true := by grind [update,yesA,empty]
    refine ⟨e,h,?_⟩
    rcases firstA (i:=i) (l:=l) with y|y
    · exact y.1
    apply False.elim; apply diff
    simp [update,yesA,h,empty]
    exact afterA.trans y.symm
  rw [b] at diff
  exact False.elim (diff rfl)

theorem insertB
    (diff : lastAt i .live (u ++ j::l) (path u yesA yesA l yesB) ≠
            lastAt i .live (u ++ j::l) (path u yesA full l yesB)) :
    noA i u ∧ j.drop i = yesB ∧ noB i l := by
  rw [across,across] at diff
  rcases firstA (i:=i) (l:=u) with ⟨e,b⟩|b
  · rw [b] at diff
    have h : j.drop i = yesB := by
      generalize j.drop i = d at *
      rcases d with ⟨x,y⟩
      cases x <;> cases y <;> first | rfl | exact False.elim (diff rfl)
    refine ⟨e,h,?_⟩
    rcases firstB (i:=i) (l:=l) with y|y
    · exact y.1
    apply False.elim; apply diff
    rw [h]
    exact y.trans afterB.symm
  rw [b] at diff
  exact False.elim (diff rfl)

theorem separates {c d : Pair} (h : Solves g (u ++ j::l))
    (x : exclusive a) (y : exclusive c) (z : ¬exclusive d) :
    ∃ i ∈ g, lastAt i .live (u ++ j::l) (path u a yesA l c) ≠
      lastAt i .live (u ++ j::l) (path u a d l c) := by
  apply Classical.byContradiction
  intro n
  have good : alone (path u a yesA l c) := by
    simp only [alone,path,steady,List.mem_append,List.mem_cons,or_imp,forall_and]
    exact ⟨fun _ m => (List.eq_of_mem_replicate m).symm ▸ x,
      fun _ e => e.symm ▸ yes_a,fun _ m => (List.eq_of_mem_replicate m).symm ▸ y⟩
  have v := h (w:=path u a yesA l c) (v:=path u a d l c) (by simp [path,steady])
    (by simp [path,steady]) (fun i m => Classical.byContradiction (fun f => n ⟨i,m,f⟩)) good
  exact z (v _ (by simp [path]))

theorem necessary (h : Solves g l) : Boundaries g l := by
  rintro u j t rfl
  obtain ⟨i,m,e⟩ := separates (d:=empty) h yes_b yes_a (fun g => g rfl)
  obtain ⟨k,v,f⟩ := separates (d:=full) h yes_a yes_b (fun g => g rfl)
  exact ⟨⟨i,m,removeA e⟩,⟨k,v,insertB f⟩⟩

end Pinwheel.Collective.Flow.Bank
