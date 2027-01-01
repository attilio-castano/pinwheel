import Pinwheel.Collective.FlowTrioCheck

/-! The common stem lets an empty roster act as a branch condition.
Only this input goes on to vote. The others still remember their members. -/
namespace Pinwheel.Collective.Flow.Trio

open Screen Cmd

variable {ι : Type} {g : List ι} {x y d : Mask ι} {w : List (Cmd ι)}

theorem begins [DecidableEq (Mask ι)] (c : Covers g) (z : Role.filled d) :
    run g (enroll x) (stem.map (rename d)) =
      if x = nobody then enroll everybody else blocked x := by
  have f := Role.actual (x:=x) c z
  have e := List.all_eq_true.mp (List.all_eq_true.mp opens _ (f false)) _ (f true)
  have m := Role.carries c Role.picture valid e
  obtain ⟨r,u,t⟩ := m
  have p := (ordered_macro (g:=g) (s:=enroll x) (Role.valid (f:=d) (valid (w:=stem)))) _ decode_encode
  rw [u _ decode_encode] at p
  rw [run,renamed,finish,←p,t]
  simp only [Role.matches_iff c Role.picture]
  change (if x = nobody then enroll everybody else blocked Prod.snd) ∘ Role.tag d x = _
  split <;> rfl

variable [DecidableEq (Mask ι)]

def first (y : Mask ι) (m : Bool) : InPlace.Edit (Mask ι) := ⟨nobody,y,m⟩

theorem exchange (c : Covers g) (z : Role.filled d) :
    run g (enroll x) (proper.map (rename d)) = enroll (InPlace.swap nobody d x) := by
  exact realize c z proper_check

theorem change_full (c : Covers g) (z : Role.filled d) :
    run g (enroll x) (full.map (rename d)) = enroll (InPlace.swap nobody everybody x) := by
  exact realize c z full_check

theorem collapse (c : Covers g) (z : Role.filled d) :
    run g (enroll x) (put.map (rename d)) = enroll (InPlace.edit x (first d true)) := by
  exact realize c z put_check

theorem merge_full (c : Covers g) :
    run g (enroll x) [A nobody] = enroll (InPlace.edit x (first everybody true)) := by
  change Core.run g (enroll x) [Core.breathe ι] = _
  rw [Core.wake]
  simp only [InPlace.edit,first,if_true,Core.lifted]
  split <;> grind [Core.clear_iff]

variable [DecidableEq ι] {i : ι}

omit [DecidableEq (Mask ι)] in
theorem uniform (u : solo i = everybody) : x = nobody ∨ x = everybody := by
  have z (j : ι) : j = i := by simpa [solo,everybody] using congrFun u j
  cases e : x i
  · exact .inl (funext fun j => by rw [z j]; exact e)
  exact .inr (funext fun j => by rw [z j]; exact e)

theorem one (c : Covers g) (u : solo i = everybody) :
    run g (enroll x) [A everybody] = enroll (InPlace.swap nobody everybody x) := by
  have ne : (everybody : Mask ι) ≠ nobody := fun h => Bool.false_ne_true (congrFun h i).symm
  change step g (Core.A false everybody everybody).emit (enroll x) = _
  have h : (answers g (Core.A false everybody everybody).emit (enroll x)).left = seen g x everybody :=
    (early_vote (v:=⟨everybody,everybody⟩) (pay:=false)).trans Fallback.called
  funext j
  rw [step]
  rcases uniform (x:=x) u with rfl|rfl
  · rw [(Core.clear_iff c).mpr rfl] at h
    rw [InPlace.swap,if_pos rfl]
    generalize answers g _ _ = p at *
    simp [advance,enroll,showAt,Core.A,Core.Op.emit,h,nobody,everybody]
  have k : seen g everybody everybody = true := seen_iff.mpr ⟨i,c i,rfl,rfl⟩
  rw [InPlace.swap,if_neg ne,if_pos rfl]
  simp [advance,enroll,showAt,Core.A,Core.Op.emit,issue,nobody,everybody] at h ⊢
  grind

end Pinwheel.Collective.Flow.Trio
