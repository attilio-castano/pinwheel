import Pinwheel.Collective.Alignment

/-! A word specialization in terms of Lean's order-preserving sublist relation. -/
namespace Pinwheel.Collective.Alignment

variable {B : Grid} {m n i j t k s : Nat} {b d a : Bool}

variable {α : Type} (x y : Nat → α) {s : List α} {c : α}

def word (m : Nat) := (List.range m).map x

def Common (m n : Nat) (s : List α) :=
  s.Sublist (word x m) ∧ s.Sublist (word y n)

theorem word.next (m) : word x (m+1) = word x m ++ [x m] := by
  simp [word,List.range_succ]

theorem word.extend (p : s.Sublist (word x i)) (le : i ≤ m) : s.Sublist (word x m) := by
  induction le
  · exact p
  rename_i j _ ih
  rw [next]; exact ih.trans (List.sublist_append_left _ _)

theorem word.add (p : s.Sublist (word x i)) (lt : i < m) :
    (s ++ [x i]).Sublist (word x m) := by
  apply extend x _ (show i+1 ≤ m from lt)
  rw [next]; exact p.append_right _

theorem word.last (p : (s ++ [c]).Sublist (word x m)) :
    ∃ i, i < m ∧ x i = c ∧ s.Sublist (word x i) := by
  induction m
  · simp [word] at p
  rename_i m ih
  have step := p.reverse; rw [next] at step; simp only [List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.cons_append] at step
  rcases List.sublist_cons_iff.mp step with before|⟨r,h,left⟩
  · have sub : (s ++ [c]).Sublist (word x m) := by
      simpa using before.reverse
    obtain ⟨i,lt,eq,ok⟩ := ih sub
    exact ⟨i,by omega,eq,ok⟩
  obtain ⟨eq,rfl⟩ := List.cons.inj h
  exact ⟨m,by omega,eq.symm,by simpa using left.reverse⟩

variable [DecidableEq α]

def matrix : Grid := fun i j => decide (x i = y j)

theorem word.pairs (p : Chain (matrix x y) m n k) :
    ∃ s, Common x y m n s ∧ s.length = k := by
  induction p
  · exact ⟨[],⟨List.nil_sublist _,List.nil_sublist _⟩,rfl⟩
  rename_i m n i j k lo hi hit prev ih
  obtain ⟨s,⟨l,r⟩,eq⟩ := ih
  have same : x i = y j := of_decide_eq_true hit
  refine ⟨s ++ [x i],⟨add x l lo,?_⟩,by simp [eq]⟩
  rw [same]; exact add y r hi

theorem word.chain (p : Common x y m n s) :
    Chain (matrix x y) m n s.length := by
  generalize eq : s.length = t
  induction t generalizing m n s
  · exact .empty _ _
  rename_i k ih
  rcases List.eq_nil_or_concat s with h|⟨r,v,h⟩
  · subst s; simp at eq
  rw [List.concat_eq_append] at h; subst s
  obtain ⟨i,lo,left,l⟩ := last x p.1
  obtain ⟨j,hi,right,r⟩ := last y p.2
  refine Chain.more lo hi (decide_eq_true (left.trans right.symm)) ?_
  exact ih ⟨l,r⟩ (by simpa using eq)

theorem lcs (m n) :
    let k := count (stream (matrix x y) m) n
    (∃ s, Common x y m n s ∧ s.length = k) ∧
      ∀ t, Common x y m n t → t.length ≤ k := by
  have best := correct (matrix x y) m n
  exact ⟨word.pairs x y best.attained,fun _ h => best.bound _ (word.chain x y h)⟩

end Pinwheel.Collective.Alignment
