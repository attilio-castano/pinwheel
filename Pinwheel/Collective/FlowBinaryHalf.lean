import Pinwheel.Collective.FlowBinaryFlip

/-! Sweep then flip. Except at one state, this negates the selected
bit and copies the new bit into the flag. -/
namespace Pinwheel.Collective.Flow.Binary

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {x y m : Mask ι} {b : Bool}
  {s u r : Pool ι} {w v : List (Bool × Mask ι)}
  [DecidableEq ι] {l : List ι}

def half (g : List ι) (i : ι) := sweep (g.erase i) ++ flip i

def exchange (g : List ι) (i : ι) :=
  [A everybody] ++ half g i ++ half g i ++ [A nobody]

def assign (g : List ι) (i : ι) :=
  [A everybody] ++ half g i ++ [A nobody] ++ turn i

theorem ordinary (c : Covers g) (ok : x ≠ nobody ∨ b = true) :
    Does g (pack x b) (half g i) (pack (negate i x) (!x i)) := by
  apply (fold c).thenDo
  apply toggle c
  rcases ok with e|e
  · have v : ∃ j, x j = true := by simpa [funext_iff,nobody] using e
    obtain ⟨j,v⟩ := v
    by_cases h : j = i
    · exact .inr (h ▸ v)
    left
    rw [Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨j,(List.mem_erase_of_ne h).mpr (c j),v⟩)
  exact .inl (by simp [e])

theorem exceptional (c : Covers g) :
    Does g (pack nobody false) (half g i) (pack nobody true) := by
  have d := fold (l:=g.erase i) (x:=nobody) (b:=false) c
  have e : (g.erase i).any nobody = false := by simp [←Bool.not_eq_true,nobody]
  rw [e] at d
  exact d.thenDo (exception c)

theorem from_zero (c : Covers g) :
    Does g (enroll nobody) (exchange g i) (enroll (solo i)) := by
  rw [←unit]
  exact (((start c).thenDo (exceptional c)).thenDo (ordinary c (.inr rfl))).thenDo (close c)

theorem from_i (c : Covers g) :
    Does g (enroll (solo i)) (exchange g i) (enroll nobody) := by
  have ne : solo i ≠ nobody := fun h => Bool.false_ne_true (by simpa [solo,nobody] using (congrFun h i).symm)
  have t := ordinary (i:=i) (b:=false) c (.inl ne)
  rw [unit_back,show (!solo i i) = false by simp [solo]] at t
  exact (((start c).thenDo t).thenDo (exceptional c)).thenDo (close c)

theorem fixed (c : Covers g) (e : x ≠ nobody) (h : x ≠ solo i) :
    Does g (enroll x) (exchange g i) (enroll x) := by
  have k : negate i x ≠ nobody := fun p => h (by rw [←twice (x:=x) (i:=i),p,unit])
  have t := ((start c).thenDo (ordinary (i:=i) c (.inl e))).thenDo (ordinary (i:=i) c (.inl k))
  rw [twice] at t
  exact t.thenDo (close c)

theorem swap [DecidableEq (Mask ι)] (c : Covers g) :
    Does g (enroll x) (exchange g i) (enroll (InPlace.swap nobody (solo i) x)) := by
  rw [InPlace.swap]
  split
  · subst x; exact from_zero c
  split
  · subst x; exact from_i c
  exact fixed c ‹_› ‹_›

theorem merge [DecidableEq (Mask ι)] (c : Covers g) :
    Does g (enroll x) (assign g i) (enroll (InPlace.edit x ⟨nobody,solo i,true⟩)) := by
  simp only [InPlace.edit,if_true]
  split
  · subst x
    rw [←unit]
    exact (((start c).thenDo (exceptional c)).thenDo (close c)).thenDo (negated c)
  have t := (((start c).thenDo (ordinary (i:=i) c (.inl ‹_›))).thenDo (close c)).thenDo (negated (i:=i) c)
  rwa [twice] at t

theorem prices (c : Covers g) :
    (exchange g i).length = 8*g.length-2 ∧ (assign g i).length = 4*g.length+5 := by
  have e := List.length_pos_of_mem (c i)
  simp only [exchange,assign,half,sweep_size,List.length_erase_of_mem (c i),List.length_append]
  simp [turn,flip]
  omega

end Pinwheel.Collective.Flow.Binary
