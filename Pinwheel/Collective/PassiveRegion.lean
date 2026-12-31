import Pinwheel.Collective.PassiveUnion

/-! Classify a path by its hits. Unless both inputs were inverted
at every hit, at least one inverted test has been saved. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}
variable {l : List (Pattern p q)} {h g : Pattern p q}
variable {m : Nat} {b : Trial p q}

def Record (k : Nat) (u : Trial p q) :=
  (∃ l : List (Pattern p q), l.length ≤ 2*k ∧ u = missing l) ∨
  (∃ (c : Pattern p q) (l : List (Pattern p q)), l.length < 2*k ∧ u = region c l)

def weight (p q k : Nat) :=
  if k = 0 then 0 else
  min (q^p) ((p+1)^(2*k - (if 2*k < p then 2 else 1)))

theorem Record.zero : Record 0 (fun _ : Panel p q => True) := by
  exact Or.inl ⟨[],Nat.le_refl _,by funext z; simp [missing]⟩

theorem Record.hit (old : Record k u) (test : Allowed b) :
    Record (k+1) (fun z => u z ∧ b z) := by
  rcases old with ⟨l,len,rfl⟩|⟨g,l,len,rfl⟩ <;> cases test
  · rename_i c
    refine Or.inr ⟨c,l,by omega,?_⟩
    funext z
    exact propext and_comm
  · rename_i c d
    refine Or.inr ⟨c,d::l,by simp; omega,?_⟩
    funext z
    rw [region,missing.cons,and_comm,and_assoc]
  · rename_i c d
    refine Or.inl ⟨c::d::l,by simp; omega,?_⟩
    funext z
    rw [missing.cons,missing.cons,and_comm,and_assoc]
  · rename_i c
    refine Or.inr ⟨fun i => (g i).both (c i),l,by omega,?_⟩
    funext z
    rw [region,region,← both]
    simp [and_assoc,and_left_comm,and_comm]
  · rename_i c d
    refine Or.inr ⟨fun i => (g i).both (c i),d::l,by simp; omega,?_⟩
    funext z
    rw [region,region,← both]
    simp [missing.cons,and_assoc,and_left_comm,and_comm]
  rename_i c d
  refine Or.inr ⟨g,c::d::l,by simp; omega,?_⟩
  funext z
  simp [region,missing.cons,and_assoc,and_left_comm,and_comm]

theorem region.estimate (a : Fin q) (c : Pattern p q)
    (pos : 0 < k) (cost : l.length-1 ≤ 2*k - (if 2*k < p then 2 else 1)) :
    Few (Critical (region c l)) (weight p q k*(2^q)^p) := by
  rw [weight,if_neg (Nat.ne_of_gt pos),Nat.min_def]
  generalize he : (if 2*k < p then 2 else 1) = shift at *
  split
  · obtain ⟨u,_,len,whole⟩ := faces p q
    rw [Nat.mul_pow,Nat.mul_comm] at len
    exact ⟨u,Nat.le_of_eq len,fun x _ => whole x⟩
  obtain ⟨u,len,all⟩ := region.price a c l
  exact ⟨u,Nat.le_trans len (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) cost)),all⟩

theorem Record.estimate (rows : 0 < p) (a : Fin q) (valid : Record k u) :
    Few (Critical u) (weight p q k*(2^q)^p) := by
  rcases valid with ⟨l,len,rfl⟩|⟨g,l,len,rfl⟩
  · by_cases short : l.length < p
    · exact ⟨[],Nat.zero_le _,fun _ ok => False.elim ((Nat.not_le_of_lt short) (missing.width ok))⟩
    have eq : missing l = region (empty p q) l := by
      funext z
      simp [region,land,empty,Cube.read]
    rw [eq]
    exact region.estimate a _ (by omega) (by split <;> omega)
  exact region.estimate a _ (by omega) (by split <;> omega)

theorem polarities {r : Tree p q A} (rows : 0 < p) (cols : 0 < q)
    (sensitive : Changes f) (legal : r.legal Allowed) (ok : ∀ z, r.runs z (f z) t k) :
    q^p ≤ quota (weight p q) t k 0 := by
  have space := faces p q
  rw [Nat.mul_pow] at space
  exact limit (sampleAt := fill) (live := fun _ _ => True) (Path := Record) (f := f)
    space (Nat.pow_pos (Nat.pow_pos (by decide))) (fun e w i _ => sensitive e w i)
    Record.zero (fun _ _ _ => Record.hit)
    (fun _ _ valid => (valid.estimate rows ⟨0,cols⟩).imp fun _ ⟨w,on,no⟩ =>
      ⟨w,on,fun i => no i trivial⟩) legal ok

end Pinwheel.Collective.Passive
