import Pinwheel.Collective.FlowAskCost

/-! Convert any family of distinguishable nonempty teams into a lower
bound on the controls. The decoder may have every calendar for free. -/
namespace Pinwheel.Collective.Flow.Meeting

open Screen (Mask nobody everybody seen)
open Library

variable {ι α : Type} {p d b : Nat} {P : Choice.Rule ι}
  {name : ι → Fin p} {fields : α → List (Field ι)}
  {i : Fin p} {j : Fin d} {a z : α}
  {u v : Fin d → Bool} {board : Matrix p d}

def omitZero (i : Fin (2^d-1)) : Fin (2^d) :=
  let z := Dispatch.unpack (fun _ : Fin d => false)
  ⟨if i.val < z.val then i.val else i.val+1,by split <;> omega⟩

def setting (i : Fin (2^d-1)) := Admit.words d (omitZero i)

structure Controls (P : Choice.Rule ι) (name : ι → Fin p)
    (fields : α → List (Field ι)) (d b : Nat) where
  write : α → (Fin d → Bool) → Admit.Message b
  read : Matrix p d → Admit.Message b → Bool
  exact : ∀ board a u, read board (write a u) = response P name fields board a u

variable {s t : Nat} {l : Fin s → α}

theorem uniqueSetting : Function.Injective (setting (d:=d)) := by
  intro x y e
  have z := congrArg Fin.val (Admit.words_inj _ e)
  simp only [omitZero] at z
  apply Fin.ext
  split at z <;> split at z <;> omega

theorem nonemptySetting (x : Fin (2^d-1)) : SomeOne (setting x) := by
  by_cases h : SomeOne (setting x)
  · exact h
  have q : setting x = fun _ => false := funext fun j =>
    Bool.eq_false_iff.mpr (fun e => h ⟨j,e⟩)
  apply False.elim
  have z := congrArg Dispatch.unpack q
  rw [setting,Dispatch.roundTrip] at z
  have r := congrArg Fin.val z
  simp only [omitZero] at r
  split at r <;> omega

theorem pairs (u : Fin s → Fin t → Admit.Message b)
    (e : ∀ i j k r, u i j = u k r → i = k ∧ j = r) : s*t ≤ 2^b := by
  by_cases h : 0 < s
  · let left (i : Fin (s*t)) : Fin s := ⟨i.val%s,Nat.mod_lt _ h⟩
    let right (i : Fin (s*t)) : Fin t := ⟨i.val/s,Nat.div_lt_of_lt_mul i.isLt⟩
    have a (i : Fin (s*t)) : (left i).val+s*(right i).val = i.val := Nat.mod_add_div _ _
    apply Rounds.bitCost (p:=1) (fun i => Admit.binary (u (left i) (right i)))
    intro i j r
    obtain ⟨z,w⟩ := e _ _ _ _ (Admit.binary_inj r)
    apply Fin.ext
    rw [←a i,z,w,a]
  simp [show s = 0 by omega]

theorem Controls.cost (m : Controls P name fields d b)
    (distinct : Function.Injective (team P name fields ∘ l))
    (all : ∀ i, ∃ j, team P name fields (l i) j) : s*(2^d-1) ≤ 2^b := by
  apply pairs (fun i j => m.write (l i) (setting j))
  intro i j k r h
  have e : Same P name fields (l i) (setting j) (l k) (setting r) := by
    intro y
    rw [←m.exact,←m.exact,h]
  have a := nonemptySetting j
  exact ⟨distinct (e.elected a),uniqueSetting (e.dates a (all i))⟩

theorem unique (h : Only P name fields a i) :
    team P name fields a = (fun j => i = j) := by
  funext j
  apply propext
  constructor
  · rintro ⟨w,e,rfl⟩
    exact (h.2 w e).symm
  rintro rfl
  obtain ⟨q,z⟩ := h.1
  exact ⟨q,z,h.2 q z⟩

theorem Addresses.extra (c : Addresses P name fields)
    (big : ∃ i j, i ≠ j ∧ team P name fields a i ∧ team P name fields a j) :
    ∃ k : Fin (p+1) → α, Function.Injective (team P name fields ∘ k) ∧
      ∀ i, ∃ j, team P name fields (k i) j := by
  obtain ⟨i,j,neq,r,u⟩ := big
  let k := Fin.lastCases (motive:=fun _ : Fin (p+1) => α) a (fun q => (c q).choose)
  have atLast : k (Fin.last p) = a := Fin.lastCases_last
  have atJob (q : Fin p) : team P name fields (k q.castSucc) = (fun h => q = h) := by
    rw [show k q.castSucc = _ from Fin.lastCases_castSucc q]
    exact unique (c q).choose_spec
  refine ⟨k,?_,?_⟩
  · intro x y e
    simp only [Function.comp_apply] at e
    cases x using Fin.lastCases <;> cases y using Fin.lastCases
    · rfl
    · rw [atLast,atJob] at e; rw [e] at r u; exact (neq (r.symm.trans u)).elim
    · rw [atLast,atJob] at e; rw [←e] at r u; exact (neq (r.symm.trans u)).elim
    rename_i h t
    rw [atJob,atJob] at e
    have z : h = t := (congrFun e t).mpr rfl
    rw [z]
  intro x
  cases x using Fin.lastCases
  · exact ⟨i,by rw [atLast]; exact r⟩
  rename_i z
  exact ⟨z,by rw [atJob]⟩

theorem Addresses.width {ds : Admit.Message s → List (Field ι)}
    (c : Addresses P name ds)
    {q : Admit.Message s} (big : ∃ i j, i ≠ j ∧ team P name ds q i ∧ team P name ds q j) :
    p+1 ≤ 2^s := by
  obtain ⟨k,e,_⟩ := c.extra big
  apply Rounds.bitCost (p:=1) (fun i => Admit.binary (k i))
  intro i j z
  apply e
  simp [Admit.binary_inj z]

theorem Controls.bound (m : Controls P name fields d b)
    (c : Addresses P name fields)
    (big : ∃ i j, i ≠ j ∧ team P name fields a i ∧ team P name fields a j) :
    (p+1)*(2^d-1) ≤ 2^b := by
  obtain ⟨k,e,r⟩ := c.extra big
  exact m.cost e r

theorem large (h : (256+1)*(2^256-1) ≤ 2^b) : 265 ≤ b := by
  have z : 2^264 < 2^b := Nat.lt_of_lt_of_le (by decide +kernel) h
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp z

end Pinwheel.Collective.Flow.Meeting
