import Pinwheel.Collective.AxesCompiler

/-! When each block is one bit, the even bank should directly ask whether either publisher set the flag. -/
namespace Pinwheel.Collective.Axes

open Rectangle (Label Box Board dot sum size mass whole matrix votes hits active Correct)
variable {n d e : Nat} {x z y u v : Label} {l : List Box} {r q : Box}
open Rectangle (collapse Supported Wired)
open Coincidence (Banks hit Coded)
variable {fs : List (Label → Bool)} {b : Banks}
open Layers (cube member)
open Rectangle (Spans)
open Coincidence (Filters Enough)
variable {g : Label → Label} {t : Label → Bool}

def tiny : Banks :=
  ⟨(banks 1 1).first,
    [⟨empty 1 1,fun _ => true⟩,⟨fun _ => true,empty 1 1⟩]⟩

def schedule (d e : Nat) := if d+e = 2 then tiny else banks d e

theorem sizeTwo (h : x.length = 2) : ∃ a b : Bool, x = [a,b] := by
  cases x
  · contradiction
  rename_i a x
  cases x
  · simp at h
  rename_i b x
  simp at h
  exact ⟨a,b,by rw [h]⟩

theorem tinyWorks : Works 2 tiny := by
  intro x y h k
  obtain ⟨i,j,rfl⟩ := sizeTwo h
  obtain ⟨p,q,rfl⟩ := sizeTwo k
  rw [hit,show tiny.first = (banks 1 1).first by rfl,earlyLaw _ _ rfl rfl]
  have v : active tiny.last [i,j] [p,q] = (empty 1 1 [i,j] || empty 1 1 [p,q]) := by
    simp [tiny,active,Box.holds]
  rw [v]
  cases i <;> cases j <;> cases p <;> cases q <;> rfl

theorem always : Spans (d+e) (alphabet d e) (fun _ => true) := by
  intro x h _
  by_cases v : empty d e x = true
  · exact ⟨_,List.mem_cons_self,v,fun _ _ _ => rfl⟩
  have u := (present h (Bool.eq_false_iff.mpr v)).1
  have p := (oneCode (d:=d) (e:=e)).1.subset (List.mem_map_of_mem u)
  exact ⟨_,p,by simp,fun _ _ _ => rfl⟩

theorem tinyFits : Enough 2 (alphabet 1 1) [tiny] := by
  intro l p r t
  simp only [Coincidence.interleave,tiny,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl
  · exact fits _ List.mem_cons_self r t
  simp at t
  rcases t with rfl|rfl
  · exact ⟨atom List.mem_cons_self,always (d:=1) (e:=1)⟩
  exact ⟨always (d:=1) (e:=1),atom List.mem_cons_self⟩

end Pinwheel.Collective.Axes
