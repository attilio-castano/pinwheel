import Pinwheel.Collective.AssignmentClock

/-! An arbitrary local decoder of the first selected high is an ordered decision list. -/
namespace Pinwheel.Collective.Listen

open Assignment (level score Pulse filtered)
open Standings (Field)

variable {ι : Type} {g : List ι} {i j v : ι} {h a : Field ι}
  {xs ys : List (Field ι)} {bs cs ms : List Bool} {d k n m : Nat} {b : Bool}

def bits (xs : List (Field ι)) (i : ι) := xs.map fun p => p i

def halt (bs ms : List Bool) := level (bs.zipWith (· && ·) ms)

def whenAt (xs : List (Field ι)) (ms : List Bool) (i : ι) := halt (bits xs i) ms

def Reads (g : List ι) (xs : List (Field ι)) (a : Field ι) :=
  ∃ ms, ms.length = xs.length ∧ ∃ f : Nat → Bool, ∀ i ∈ g, f (whenAt xs ms i) = a i

def Free (g : List ι) (xs : List (Field ι)) := ∀ a, Reads g xs a

theorem first : whenAt (h::xs) (b::ms) i =
    if h i && b then 1 else whenAt xs ms i + 1 := by
  rfl

theorem none : whenAt ([] : List (Field ι)) ms i = 1 := by
  rfl

theorem tail (read : Reads g (h::xs) a) {g' : List ι} (sub : g' ⊆ g)
    (block : ∀ i ∈ g', h i = true → ∃ j ∈ g, h j = true ∧ a i ≠ a j) :
    Reads g' xs a := by
  obtain ⟨m,len,f,u⟩ := read
  cases m
  · simp at len
  rename_i b ms
  refine ⟨ms,by simpa using len,fun n => f (n+1),?_⟩
  intro i p
  have v := u i (sub p)
  rw [first] at v
  cases e : h i && b
  · simpa [e] using v
  · obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp e
    obtain ⟨j,q,l,ne⟩ := block i p x
    have w := u j q
    rw [first,l,y] at w
    rw [e] at v
    exact False.elim (ne (v.symm.trans w))

theorem restrict {g' : List ι} (read : Reads g xs a) (sub : g' ⊆ g)
    (e : ∀ i ∈ g', a i = h i) : Reads g' xs h := by
  obtain ⟨m,len,f,u⟩ := read
  exact ⟨m,len,f,fun i p => (u i (sub p)).trans (e i p)⟩

theorem peel [DecidableEq ι] (free : Free g (h::xs)) (nodup : g.Nodup)
    (victim : v ∈ g) (lead : (∃ j ∈ g, h j = true) → h v = true) :
    Free (g.erase v) xs := by
  intro a
  have sub : g.erase v ⊆ g := List.erase_sublist.subset
  by_cases b : ∃ j ∈ g.erase v, h j = true
  · obtain ⟨j,hj,e⟩ := b
    have p := lead ⟨j,sub hj,e⟩
    let f : Field ι := fun i => if i = v then !a j else a i
    have keep : ∀ i ∈ g.erase v, f i = a i := by
      intro i u
      have z : i ≠ v := by rintro rfl; exact nodup.not_mem_erase u
      simp [f,z]
    apply restrict (g:=g.erase v) (a:=f) _ (fun _ h => h) keep
    apply tail (free f) sub
    intro i _ _
    by_cases ne : f i = f v
    · refine ⟨j,sub hj,e,?_⟩
      rw [keep j hj,ne]
      simp [f]
    · exact ⟨v,victim,p,ne⟩
  · exact tail (free a) sub (fun i m y => False.elim (b ⟨i,m,y⟩))

theorem capacity (free : Free g xs) (nodup : g.Nodup) : g.length ≤ xs.length + 1 := by
  classical
  induction xs generalizing g
  · cases g
    · simp
    rename_i i g
    cases g
    · simp
    rename_i j g
    have ne : i ≠ j := fun e => (List.nodup_cons.mp nodup).1 (by simp [e])
    obtain ⟨ms,_,f,u⟩ := free (fun x => decide (x = i))
    have l := u i (by simp)
    have r := u j (by simp)
    simp [none,Ne.symm ne] at l r
    simp [l] at r
  rename_i h xs ih
  by_cases empty : g = []
  · simp [empty]
  obtain ⟨v,m,p⟩ : ∃ v ∈ g, ((∃ j ∈ g, h j = true) → h v = true) := by
    by_cases e : ∃ j ∈ g, h j = true
    · obtain ⟨j,m,l⟩ := e
      exact ⟨j,m,fun _ => l⟩
    · obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil g empty
      exact ⟨v,m,fun u => False.elim (e u)⟩
  have a := ih (peel free nodup m p) (nodup.erase v)
  rw [List.length_erase_of_mem m] at a
  rw [List.length_cons]
  omega

end Pinwheel.Collective.Listen
