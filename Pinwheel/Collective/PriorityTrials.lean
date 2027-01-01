import Pinwheel.Collective.PriorityDecode

/-! Use the winning peer's complete public payload to meet the challenges in the converse proof. -/
namespace Pinwheel.Collective.Priority

open Inhibit Election Alphabet

variable {n w k t x y z l b : Nat} {r : Nat → Nat}

def roles (r : Nat → Nat) : Anchor.Roles Entry r :=
  ⟨fun i => ⟨i,0⟩,fun i x => ⟨i,x.val⟩⟩

def program (r : Nat → Nat) (w : Nat) := (code r (id : Entry → Entry) w).map packet

variable {g : Group Entry} {d : Entry}

theorem old (past : Anchor.Past (roles r) k g) : Inside id g k := by
  induction past
  · simp [Inside]
  · rename_i j g h x ih
    intro i hi
    rcases List.mem_cons.mp hi with e|tail
    · subst i; exact Nat.lt_succ_self _
    rcases List.mem_cons.mp tail with e|tail
    · subst i; exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (ih i tail)

theorem add (a : Inside id g k) (lt : k < n) (y : Nat) :
    Inside id (⟨k,y⟩ :: g) n ∧ Top id (⟨k,y⟩ :: g) ⟨k,y⟩ := by
  refine ⟨?_,by simp,?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with e|t
    · subst i; exact lt
    · exact Nat.lt_trans (a i t) lt
  · intro i hi
    rcases List.mem_cons.mp hi with e|t
    · subst i; exact Nat.le_refl _
    · exact Nat.le_of_lt (a i t)

theorem pair (a : Inside id g k) (lt : k < n) (y : Nat) :
    Inside id (⟨k,y⟩ :: ⟨k,0⟩ :: g) n ∧ Top id (⟨k,y⟩ :: ⟨k,0⟩ :: g) ⟨k,0⟩ := by
  obtain ⟨l,b,c⟩ := add a lt 0
  refine ⟨?_,by simp,?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with e|t
    · subst i; exact lt
    · exact l i t
  · intro i hi
    rcases List.mem_cons.mp hi with e|t
    · subst i; exact Nat.le_refl _
    · exact c i t

theorem alone (a : Inside id g k) (y j : Nat) :
    flags id (⟨k,y⟩ :: ⟨k,0⟩ :: g) k j = y.testBit j := by
  have quiet : flags id g k j = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨i,hi,x⟩ := List.any_eq_true.mp e
    have b := a i hi
    simp at x b
    omega
  unfold flags at quiet ⊢
  rw [List.any_cons,List.any_cons,quiet]
  simp

theorem response (past : Anchor.Past (roles r) k g) (lt : k < n) (lim : used r n ≤ 2^w)
    (y : Fin (2^r k)) :
    Anchor.trial (program r w) g ((roles r).fixed k) ((roles r).other k) y % 2^r k = y.val := by
  obtain ⟨h,a⟩ := pair (old past) lt y.val
  change answer r id (⟨k,y.val⟩ :: ⟨k,0⟩ :: g) w % 2^r k = y.val
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases e : j < r k
  · exact (payload a h lim e).trans (alone (old past) y.val j)
  · have le := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_lt e)
    rw [Nat.testBit_mod_two_pow,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt le)]
    simp [e]

theorem attain (lim : used r n ≤ 2^w) : Anchor.Works (roles r) (program r w) n := by
  intro k lt g past
  obtain ⟨one,first⟩ := add (old past) lt 0
  constructor
  · exact (remain first one lim first.1).mpr rfl
  · intro b hb held
    have e := (remain first one lim (List.mem_cons_of_mem _ hb)).mp held
    exact Nat.ne_of_lt (old past b hb) e
  · intro j
    obtain ⟨two,a⟩ := pair (old past) lt j.val
    exact (remain a two lim a.1).mpr rfl
  · intro x y eq
    have q := congrArg (· % 2^r k) eq
    exact Fin.ext ((response past lt lim x).symm.trans (q.trans (response past lt lim y)))

theorem optimal :
    (∃ xs : List (Command Entry), xs.length = w ∧ Anchor.Works (roles r) xs n) ↔
      used r n ≤ 2^w := by
  constructor
  · rintro ⟨xs,rfl,ok⟩
    exact Anchor.lower ok
  · intro lim
    exact ⟨program r w,by simp [program,code_size],attain lim⟩

def alarm (k : Nat) := if k=15 then 4 else 0
def middle (k : Nat) := if k=1 then 1 else 0

theorem alarm_cost :
    used alarm 16 = 32 ∧ (∀ xs, Anchor.Works (roles alarm) xs 16 → 5 ≤ xs.length) ∧
    Anchor.Works (roles alarm) (program alarm 5) 16 := by
  have value : used alarm 16 = 32 := by decide
  refine ⟨value,?_,attain (by decide)⟩
  intro xs h
  have c := Anchor.lower h
  rw [value] at c
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (show 2^5 ≤ 2^xs.length from c)

theorem middle_cost :
    (¬ ∃ xs : List (Command Entry), xs.length = 2 ∧ Anchor.Works (roles middle) xs 3) ∧
     Anchor.Works (roles middle) (program middle 3) 3 := by
  rw [optimal]
  exact ⟨by decide,attain (by decide)⟩

end Pinwheel.Collective.Priority
