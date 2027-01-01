import Pinwheel.Collective.SwitchTask

/-! Strip every path to an external destination without touching the scratch phase. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {g : Nat → Nat}
  {p l₁ l₂ : Script}
  {ys zs : List Nat}

structure Trim (K : Nat) (xs : List Nat) (g : Nat → Nat)
    (ys : List Nat) (p : Script) : Prop where
  sub : ys.Sublist xs
  closed : ∀ i ∈ ys, g i ∈ ys
  passive : Passive p
  edits : Switch.edits K p + ys.length ≤ xs.length
  length : p.length + 2*ys.length ≤ 2*xs.length
  active : ∀ i ∈ xs, i ∉ ys → Choice K p i (g i)
  keep : ∀ i, i ∉ xs ∨ i ∈ ys → Stable K p i

def Stripped (K : Nat) (xs : List Nat) (g : Nat → Nat) :=
  ∃ ys p, Trim K xs g ys p

theorem Passive.seq (a : Passive l₁) (b : Passive l₂) : Passive (l₁ ++ l₂) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (a z) (b z)

theorem sum : edits K (l₁ ++ l₂) = edits K l₁ + edits K l₂ := by
  simp [edits]

theorem Trim.more (a : Task K xs g) (hi : i ∈ xs) (out : g i ∉ xs)
    (t : Trim K (xs.erase i) g ys p) : Trim K xs g ys (send i (g i) ++ p) := by
  have size := List.length_erase_of_mem hi
  have := List.length_pos_of_mem hi
  have b := send_budget K i (g i)
  refine ⟨t.sub.trans List.erase_sublist,t.closed,b.safe.seq t.passive,?_,?_,?_,?_⟩
  · rw [sum]
    have x := b.limit
    have y := t.edits
    omega
  · rw [List.length_append,send_size]
    have v := t.length
    split <;> omega
  · intro k hk ne
    by_cases e : k = i
    · subst k
      have m := send_choice (a.index i hi) (a.target i hi).2 (Ne.symm (a.moved i hi))
      exact m.after (t.keep i (.inl a.clean.not_mem_erase))
        (t.keep _ (.inl (fun h => out (List.mem_of_mem_erase h))))
    · exact (send_other K _ e).before (t.active k (a.clean.mem_erase_iff.mpr ⟨e,hk⟩) ne)
  · intro k hk
    rcases hk with h|h
    · have u := send_other K (g i) (show k ≠ i from fun e => h (e ▸ hi))
      exact u.seq (t.keep k (.inl (fun hx => h (List.mem_of_mem_erase hx))))
    · have ne := (a.clean.mem_erase_iff.mp (t.sub.subset h)).1
      exact (send_other K _ ne).seq (t.keep k (.inr h))

theorem strip (a : Task K xs g) : Stripped K xs g := by
  suffices ∀ n, ∀ ys : List Nat, ys.length = n → Task K ys g → Stripped K ys g from
    this xs.length xs rfl a
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ys le ok
    by_cases missing : ∃ i ∈ ys, g i ∉ ys
    · obtain ⟨i,hi,out⟩ := missing
      have small : (ys.erase i).length < n := by
        have := List.length_pos_of_mem hi
        rw [List.length_erase_of_mem hi]
        omega
      obtain ⟨z,p,t⟩ := ih _ small _ rfl (ok.restrict List.erase_sublist)
      exact ⟨_,_,t.more ok hi out⟩
    · refine ⟨ys,[],List.Sublist.refl _,?_,(emptyBudget K).safe,by simp [edits],by simp,?_,?_⟩
      · exact fun i hi => Classical.byContradiction (fun h => missing ⟨i,hi,h⟩)
      · exact fun _ hi no => (no hi).elim
      · exact fun i _ => unchanged K i

theorem Trim.outside (a : Task K xs g) (b : Covered xs g) (t : Trim K zs g ys p)
    (sub : zs.Sublist xs)
    (hi : i ∈ xs) (out : i ∉ ys) : g i ∉ ys := by
  have main := t.sub.trans sub
  have core := a.restrict main
  have inj := b.distinct a
  have d : Distinct ys g := fun _ h _ e => inj _ (main.subset h) _ (main.subset e)
  have inner : Inside ys g := fun i h => ⟨core.moved i h,t.closed _ h⟩
  intro inside
  obtain ⟨j,hj,eq⟩ := onto core.toProblem inner d inside
  have ne : i ≠ j := fun e => out (e ▸ hj)
  by_cases lt : i < j
  · exact inj i hi j (main.subset hj) lt eq.symm
  · exact inj j (main.subset hj) i hi (by omega) eq

end Pinwheel.Collective.Switch
