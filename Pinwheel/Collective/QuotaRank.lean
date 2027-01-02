import Pinwheel.Collective.QuotaColumns

/-! At a power of two, every endpoint-separating count predicate needs
as many positive and negative generators as the all-hit columns. -/
namespace Pinwheel.Collective.Quota

open Classical Conversation Crossing Formula

variable {X A : Type} {n m k r d : Nat} {q : Nat → Bool}
variable {f : Formula.Query A} {z : A} {fs : List (X → Bool)}

variable {p : Formula.Index A} {t : Tree (Fin n → A) (Fin n → A)}

def Strong (n : Nat) (q : Nat → Bool) := ∀ s, iter n (side s q) 0 = true

theorem Strong.endpoints (pow : n = 2^d) (different : q 0 ≠ q n) : Strong n q := by
  subst n
  exact fun s => iter.ends s different

theorem generators (width : Rated f ⟨false,m+1⟩) (pos : 0 < n) (s : Bool)
    (ok : Solves (ask f n q) t) (strong : Strong n q) : m^n ≤ (rows s t).length := by
  obtain ⟨p,w,counted⟩ := width
  have off : Null f p.zero := fun x h => Bool.false_ne_true ((w.base x).mp h)
  have yes : Rated f ⟨false,m+1⟩ := ⟨p,w,counted⟩
  obtain ⟨a,u,len⟩ := yes.unanimousOff n pos
  have count : (a.live false).length = m^n := by
    have b := u.size
    simp only [Bool.not_false,Bool.toNat_true] at b
    change a.reps.length = m^n+1 at len
    omega
  rw [←count]
  apply u.rank
  apply extract off _ (strong s)
  intro y
  apply In.col (rows.read t y)
  intro x
  have eq := Bool.eq_iff_iff.mpr (ok y x)
  rw [eq]
  rfl

theorem common (width : Rated f ⟨false,m+1⟩) (pos : 0 < n) (someHits : 0 < m)
    (ok : Solves (ask f n q) t) (strong : Strong n q) (pub : Public t) :
    bits (m^n) + 1 ≤ t.depth := by
  have l := generators width pos true ok strong
  have r := generators width pos false ok strong
  have le : m^n+m^n ≤ 2^t.depth :=
    Nat.le_trans (Nat.add_le_add l r) (Nat.le_trans (rows.join pub) t.size)
  have hits := Nat.pow_pos someHits (n := n)
  cases eq : t.depth
  · rw [eq,Nat.pow_zero] at le; omega
  rename_i d
  rw [eq,Nat.pow_succ] at le
  exact Nat.succ_le_succ ((Layers.room _ _).mpr (by omega))

theorem lower (width : Rated f ⟨false,m+1⟩) (pos : 0 < n) (someHits : 0 < m)
    (ok : Solves (ask f n q) t) (strong : Strong n q) (s : Bool) (shared : s → Both t) :
    bits (m^n) + s.toNat ≤ t.depth := by
  cases s
  · exact (Layers.room _ _).mpr (Nat.le_trans (generators width pos true ok strong)
      (Nat.le_trans (rows.bound _ _) t.size))
  obtain ⟨u,pub,same,agrees⟩ := Also.relabel (shared rfl)
  rw [same]
  apply common width pos someHits _ strong pub
  intro y x
  rw [← agrees x y trivial trivial]
  exact ok y x

end Pinwheel.Collective.Quota
