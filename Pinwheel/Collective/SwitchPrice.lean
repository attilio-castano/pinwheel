import Pinwheel.Collective.SwitchAtoms

/-! A witness list of affected answers composes additively. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}

abbrev Op := Option Nat → Option Nat

def Cover (room : Option Nat → Prop) (a b : Op) (n : Nat) :=
  ∃ s : List (Option Nat), s.length ≤ n ∧ ∀ q, room q → a q ≠ b q → a q ∈ s

def edit (c d : Frame) (i : Nat) :=
  (c.gate i != d.gate i || c.drive i != d.drive i)

def tests (c d : Frame) (b n : Nat) :=
  ((List.range' b n).filter (edit c d)).length

def price (K : Nat) (c d : Frame) := tests c d 0 K

variable {room : Option Nat → Prop} {F G R S : Op}

theorem equal (room : Option Nat → Prop) (F : Op) : Cover room F F 0 := by
  exact ⟨[],Nat.le_refl _,fun _ _ n => False.elim (n rfl)⟩

theorem Cover.restrict (ok : Cover (fun _ => True) F G n)
    (room : Option Nat → Prop) : Cover room F G n := by
  obtain ⟨s,le,mem⟩ := ok
  exact ⟨s,le,fun q _ => mem q trivial⟩

theorem Cover.seq (one : Cover room F G n) (two : Cover room R S r)
    (stable : ∀ q, room q → room (F q)) :
    Cover room (R ∘ F) (S ∘ G) (n+r) := by
  obtain ⟨a,ha,ma⟩ := one
  obtain ⟨b,hb,mb⟩ := two
  refine ⟨a.map R ++ b,?_,?_⟩
  · rw [List.length_append,List.length_map]
    exact Nat.add_le_add ha hb
  · intro q good dif
    by_cases eq : F q = G q
    · apply List.mem_append_right
      exact mb (F q) (stable q good) (by simpa [Function.comp_def,← eq] using dif)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ma q good eq,rfl⟩)

theorem single (c d : Frame) (i : Nat) :
    Cover (fun _ => True) (act c i) (act d i) (edit c d i).toNat := by
  cases e : edit c d i
  · refine ⟨[],Nat.le_refl _,?_⟩
    intro q _ dif
    have a := gate dif
    simp [edit] at e
    exact (a.elim (fun h => h e.1) (fun h => h e.2)).elim
  · exact ⟨[effect c d i],Nat.le_refl _,fun q _ dif => by simp [change dif]⟩

theorem tape : Cover (fun _ => True) (scan c b n) (scan d b n) (tests c d b n) := by
  induction n generalizing b
  · exact equal _ id
  · rename_i n ih
    have pair := (single c d b).seq (ih (b:=b+1)) (fun _ _ => trivial)
    have count : tests c d b (n+1) = (edit c d b).toNat + tests c d (b+1) n := by
      cases e : edit c d b <;> simp [tests,List.range'_succ,e,Nat.add_comm]
    rw [count]
    exact pair

theorem frame (K : Nat) (c d : Frame) :
    Cover (valid K) (step K c) (step K d) (price K c d) := by
  obtain ⟨s,le,mem⟩ := (tape (b:=0) (n:=K) (c:=c) (d:=d)).restrict (valid K)
  refine ⟨s,le,?_⟩
  intro q v dif
  simpa [decompose v] using mem q v (by simpa [decompose v] using dif)

end Pinwheel.Collective.Switch
