import Pinwheel.Collective.VolunteerCharge
import Pinwheel.Collective.SubscriptionSelect

/-! A volunteer owns a private address and a distinct, possibly shared, second
address. Either can be reached in exactly 25 slots. -/
namespace Pinwheel.Collective.Volunteer

open Stars Subscription

variable {n m g c : Nat} {i j k : Fin n} {home backup : Fin n → Name}
  {onAir : Fin n → Bool} {sub : List (Fin n)}

structure Roster (home backup : Fin n → Name) : Prop where
  valid : Book 3 5 home backup
  level : ∀ i, rank (home i) = 4

def willing (home backup : Fin n → Name) :=
  (List.finRange n).filter fun i => decide (backup i ≠ home i)

def Offers (n c : Nat) :=
  ∃ home backup : Fin n → Name, Roster home backup ∧ (willing home backup).length = c

theorem listed_iff : i ∈ willing home backup ↔ backup i ≠ home i := by
  simp [willing,List.mem_finRange]

theorem Roster.credit (s : Roster home backup) :
    volunteers (program 3 5 home backup (fun _ => true) home) = (willing home backup).length := by
  unfold volunteers willing
  congr 1
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  have e (rs : List (Row n)) : flex rs i = true ↔ Flexible rs i := by simp [flex]
  rw [e,s.valid.option]
  simp

theorem Offers.supports (h : Offers n c) : Supports 25 n c := by
  obtain ⟨home,backup,s,rfl⟩ := h
  refine ⟨_,s.valid.dial_one (fun _ => true),?_,Nat.le_of_eq s.credit.symm⟩
  rw [program,dial_price]
  decide

theorem Roster.private_call (s : Roster home backup) (p : Fin n → Bool) (i : Fin n) :
    let rs := program 3 5 home backup p home
    Dispatch.overheadOf (calls rs i) = 25 ∧ dialed rs i = Dispatch.sole i := by
  dsimp only
  refine ⟨?_,exactly.mp (s.valid.dial_one p) i⟩
  rw [price_call,program,dial_price]
  rfl

theorem Roster.level_two (s : Roster home backup) (i : Fin n) : rank (backup i) = 4 := by
  exact (s.valid.neighbors i).valid.2.trans (s.level i)

theorem Roster.exclusive (s : Roster home backup) (m : i ∈ willing home backup) (j : Fin n) :
    ¬below (home j) (backup i) := by
  intro q
  have z := (weight q).2 ((s.level j).trans (s.level_two i).symm)
  have e := s.valid.compatible i j (by rw [z]; exact Stars.refl _)
  exact listed_iff.mp m (by rw [e] at z ⊢; exact z.symm)

theorem Roster.group_call (s : Roster home backup) (p : Fin n → Bool) (m : i ∈ willing home backup) :
    let rs := program 3 5 home backup p (fun _ => backup i)
    Dispatch.overheadOf (calls rs i) = 25 ∧
      ∀ j, dialed rs i j = true ↔ p j = true ∧ backup j = backup i := by
  dsimp only
  constructor
  · rw [price_call,program,dial_price]; rfl
  intro j
  have q := (s.valid.neighbors i).valid.1
  simp only [dialed,admit_iff,true_and,s.valid.dial_group q (s.exclusive m)]
  apply and_congr_right
  intro _
  exact ⟨fun z => (weight z).2 ((s.level_two j).trans (s.level_two i).symm),
    fun z => by rw [z]; exact Stars.refl _⟩

end Pinwheel.Collective.Volunteer
