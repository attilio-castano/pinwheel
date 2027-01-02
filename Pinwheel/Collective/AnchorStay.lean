import Pinwheel.Collective.AnchorCount
import Pinwheel.Collective.RadixClocks
import Pinwheel.Collective.RevivalRead

/-! The original participants see their old states until a new sender first changes the record. -/
namespace Pinwheel.Collective.Anchor

open Inhibit
open Radix (Live value)

variable {ι : Type} {g h : Group ι} {s r : States ι} {a b : ι}
  {u : Command ι} {xs : List (Command ι)} {k n : Nat}

def Stays (g : Group ι) (a : ι) (s : States ι) : List (Command ι) → Prop
  | [] => Live s a
  | u :: xs => Live s a ∧ Stays g a (next g u s) xs

def seen (g : Group ι) (s : States ι) (xs : List (Command ι)) :=
  value (play g s xs).words

def Same (g : Group ι) (s r : States ι) := ∀ i ∈ g, s i = r i

def Marks (b : ι) (xs : List (Command ι)) (k : Nat) :=
  ∀ h, b ∈ h → ∀ r, Stays h b r xs → (seen h r xs).testBit k = true

theorem Stays.live (h : Stays g a s xs) : Live s a := by
  cases xs
  · exact h
  · exact h.1

theorem Stays.finish (h : Stays g a s xs) : Live (play g s xs).finish a := by
  induction xs generalizing s
  · exact h
  · rename_i _ _ ih
    exact ih h.2

theorem Same.add (e : Same g s r) (u : Command ι) (b : ι) :
    yes (b::g) u r = ((listens u r b && speaks u b) || yes g u s) := by
  simp only [yes,List.any_cons]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  apply exists_congr
  intro i
  by_cases hi : i ∈ g
  · simp [listens,e _ hi]
  · simp [hi]

theorem presence (ha : a ∈ g) (h : Live s a) (u : Command ι) :
    present g u s = u.data := by
  cases z : u.data
  · simp [present,listens,z]
  · exact List.any_eq_true.mpr ⟨a,ha,by simp [listens,z,show muted (s a) = false from h]⟩

theorem Same.step (e : Same g s r) (ha : a ∈ g) (h : Live s a)
    (eq : yes (b::g) u r = yes g u s) :
    Same g (next g u s) (next (b::g) u r) := by
  have a' : Live r a := by unfold Live; rw [← e _ ha]; exact h
  intro i hi
  unfold next
  rw [eq,presence ha h,presence (List.mem_cons_of_mem b ha) a',e i hi]

theorem seen_lt (g : Group ι) (s : States ι) (xs : List (Command ι)) : seen g s xs < 2^xs.length := by
  simpa [seen,Revival.number] using Radix.fits (play g s xs).words

theorem num (g : Group ι) (s : States ι) (u : Command ι) (xs : List (Command ι)) :
    seen g s (u::xs) = 2^xs.length * (yes g u s).toNat + seen g (next g u s) xs := by
  simp [seen,play,value,Revival.number]

theorem head (g : Group ι) (s : States ι) (u : Command ι) (xs : List (Command ι)) :
    (seen g s (u::xs)).testBit xs.length = yes g u s := by
  rw [num,Nat.testBit_two_pow_mul_add _ (seen_lt _ _ _)]
  cases yes g u s <;> simp

theorem tailBit (g : Group ι) (s : States ι) (u : Command ι) (e : k < xs.length) :
    (seen g s (u::xs)).testBit k = (seen g (next g u s) xs).testBit k := by
  rw [num,Nat.testBit_two_pow_mul_add _ (seen_lt _ _ _),if_pos e]

theorem Marks.here (l : listens u s b = true) (z : speaks u b = true)
    (xs : List (Command ι)) : Marks b (u::xs) xs.length := by
  intro h hb r live
  rw [head]
  have on := (Bool.and_eq_true _ _).mp l
  apply List.any_eq_true.mpr
  exact ⟨b,hb,by simp [listens,on.1,z,show muted (r b) = false from live.1]⟩

theorem Marks.later (e : Marks b xs k) (lt : k < xs.length) (u : Command ι) :
    Marks b (u::xs) k := by
  intro h hb r live
  rw [tailBit _ _ _ lt]
  exact e h hb _ live.2

end Pinwheel.Collective.Anchor
