import Pinwheel.Collective.PassiveList
import Pinwheel.Collective.TeamSelect

/-! The same team count as the waiting network, on the subfamily with
two independent private bits per role. A single flip changes it by one. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}
open Options (hits)
open Pooling (bit)
variable {z : Panel p q} {s r : Nat → Prop}

def roster (z : Panel p q) :=
  (List.finRange p).flatMap fun i => (List.finRange q).flatMap fun j =>
    [false,true].map fun b => Team.Volunteer.mk i.val j.val (z i j b)

def plans (z : Panel p q) := Team.Full (roster z) q

noncomputable def count (z : Panel p q) := hits (plans z) p

noncomputable def parity (z : Panel p q) := count z % 2

theorem roster.filled (z : Panel p q) (i : Fin p) (j : Fin q) :
    Team.Filled (roster z) i.val j.val ↔ ∃ b, z i j b := by
  simp only [Team.Filled,roster,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨_,⟨k,l,b,_,rfl⟩,h,g,yes⟩
    have eq : k = i := Fin.ext h
    have same : l = j := Fin.ext g
    subst k l
    exact ⟨b,yes⟩
  rintro ⟨b,yes⟩
  exact ⟨_,⟨i,j,b,by cases b <;> simp,rfl⟩,rfl,rfl,yes⟩

theorem plans.fill (e : Face p q) (w : Switches p) (i : Fin p) :
    plans (fill e w) i.val ↔ w i := by
  constructor
  · intro ok
    obtain ⟨b,_,hit⟩ := (roster.filled _ i (e i).2).mp (ok _ (e i).2.isLt)
    exact hit rfl
  intro yes j lt
  exact (roster.filled _ i ⟨j,lt⟩).mpr ⟨_,rfl,fun _ => yes⟩

theorem same (ok : ∀ m, m < n → (s m ↔ r m)) : hits s n = hits r n := by
  induction n
  · rfl
  rename_i n ih
  rw [hits,hits,ih (fun m lt => ok m (by omega)),propext (ok n (by omega))]

theorem shift (lt : k < n) (no : ¬s k) (yes : r k)
    (rest : ∀ m, m < n → m ≠ k → (s m ↔ r m)) : hits s n + 1 = hits r n := by
  induction n
  · omega
  rename_i n ih
  rw [hits,hits]
  by_cases hit : n = k
  · subst n
    rw [same (s := s) (r := r) (n := k) (fun m h => rest _ (by omega) (by omega))]
    simp [bit,no,yes]
  rw [propext (rest _ (by omega) hit)]
  have := ih (by omega) fun m h => rest m (by omega)
  omega

theorem adjacent (e : Face p q) (w : Switches p) (i : Fin p) :
    count (fill e w)+1 = count (fill e (flip w i)) ∨
    count (fill e (flip w i))+1 = count (fill e w) := by
  have rest (m) (lt : m < p) (ne : m ≠ i.val) :
      plans (fill e w) m ↔ plans (fill e (flip w i)) m := by
    have diff : (⟨m,lt⟩ : Fin p) ≠ i := fun eq => ne (congrArg Fin.val eq)
    rw [plans.fill e w ⟨m,lt⟩,plans.fill e (flip w i) ⟨m,lt⟩]
    simp [flip,diff]
  by_cases on : w i
  · right
    exact shift i.isLt (by simp [plans.fill,flip,on]) ((plans.fill e w i).mpr on)
      fun m h g => (rest m h g).symm
  left
  exact shift i.isLt (fun yes => on ((plans.fill e w i).mp yes))
    (by simp [plans.fill,flip,on]) rest

theorem count.changes : Changes (count (p := p) (q := q)) := by
  intro e w i
  have := adjacent e w i
  omega

theorem parity.changes : Changes (parity (p := p) (q := q)) := by
  intro e w i
  have := adjacent e w i
  unfold parity
  omega

theorem scale {v : Nat} {l : Rules 10 24 Nat}
    (h : ∀ t ∈ l, Allowed t.1)
    (ok : (∀ z, listen v l z = count z) ∨ (∀ z, listen v l z = parity z)) :
    63403380965376 ≤ l.length := by
  change 24^10 ≤ l.length
  rcases ok with exactCount|oneBit
  · exact length (by decide) (by decide) h count.changes exactCount
  exact length (by decide) (by decide) h parity.changes oneBit

end Pinwheel.Collective.Passive
