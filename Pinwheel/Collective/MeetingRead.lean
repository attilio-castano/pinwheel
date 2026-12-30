import Pinwheel.Collective.MeetingTurn

/-! A single receiver per bridge records every possible last write to its
ring entry. The address and time to read are independent of permissions. -/
namespace Pinwheel.Collective.Meeting

open Crossing
open Classical

variable {m n t f j k i a b h l d r s : Nat}
variable {I : Type}

def back (x : Fin n) := addr (n-1) x

namespace Layout

def visit (g : Layout m n I) (f : Nat) (v : Fin n) (i : I) (j : Nat) :=
  g.active i j ∧ addr (f+j) (g.b i) = v

def Last (g : Layout m n I) (f h : Nat) (v : Fin n) (i : I) (j : Nat) :=
  j < h ∧ g.visit f v i j ∧ ∀ k u, u < h → g.visit f v k u → u ≤ j

def read (g : Layout m n I) (f h : Nat) (x y : Table m n) (r : Rail m n) (i : I) (j : Nat) :=
  (g.drive f h x y r (j+1)).b (back (g.b i))

variable {g : Layout m n I} {r : Rail m n} {u : Set m} {x y : Table m n}
variable {v : Fin n} {id : I}

theorem forward (u : Fin n) : addr 1 (back u) = u := by
  rw [back,addr.add,Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt)]
  exact Fin.ext ((Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt u.isLt))

theorem latest (p : Nat → Prop) (yes : ∃ j, j < h ∧ p j) :
    ∃ j, j < h ∧ p j ∧ ∀ k, k < h → p k → k ≤ j := by
  induction h
  · simp at yes
  rename_i h ih; by_cases high : p h
  · exact ⟨h,by omega,high,fun _ lt _ => Nat.le_of_lt_succ lt⟩
  have less (a) (lt : a < h+1) (hit : p a) : a < h := by
    have diff : a ≠ h := fun eq => high (eq ▸ hit); omega
  obtain ⟨a,lt,ok⟩ := yes; obtain ⟨b,best,live,top⟩ := ih ⟨a,less a lt ok,ok⟩
  exact ⟨b,by omega,live,fun k step on => top k (less k step on) on⟩

theorem Covers.last (full : g.Covers h) (nonempty : 0 < m) (f : Nat) (v : Fin n) :
    ∃ i j, g.Last f h v i j := by
  obtain ⟨i,j,lt,on,eq⟩ := full.phase f ⟨0,nonempty⟩ v
  have hit : g.visit f v i j := ⟨on,congrArg Prod.snd eq⟩
  obtain ⟨z,zlt,⟨k,now⟩,top⟩ := latest (fun u => ∃ l, g.visit f v l u) ⟨j,lt,i,hit⟩
  exact ⟨k,z,zlt,now,fun a b blt there => top b blt ⟨a,there⟩⟩

theorem Last.complete (atEnd : g.Last f h v id j) :
    g.reached f x y u (j+1) v ↔ g.reached f x y u h v := by
  have lt := atEnd.1; constructor
  · rintro ⟨a,b,small,hit⟩; exact ⟨a,b,by omega,hit⟩
  rintro ⟨a,b,small,on,toV,q⟩
  exact ⟨a,b,Nat.lt_succ_of_le (atEnd.2.2 a b small ⟨on,toV⟩),on,toV,q⟩

theorem Last.answer (atEnd : g.Last f h v id j) (full : g.Covers h)
    (cold : r.Holds f u) (x y : Table m n) :
    g.read f h x y r id j ↔ multiply x y u v := by
  have key : addr (f+(j+1)) (back (g.b id)) = v := by
    rw [← Nat.add_assoc, ← next, forward]; exact atEnd.2.1.2
  rw [read, drive.receiver cold atEnd.1, key, atEnd.complete,full.reached]

theorem Covers.sample (full : g.Covers h) (nonempty : 0 < m) (f : Nat) (v : Fin n) :
    ∃ i j, j < h ∧ ∀ r u, Rail.Holds r f u → ∀ x y,
      g.read f h x y r i j ↔ multiply x y u v := by
  obtain ⟨i,j,tick⟩ := full.last nonempty f v
  exact ⟨i,j,tick.1,fun _ _ cold => tick.answer full cold⟩

end Layout

end Pinwheel.Collective.Meeting
