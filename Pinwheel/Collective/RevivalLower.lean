import Pinwheel.Collective.RevivalLive

/-! A changed singleton must empty. Charge distinct final states to distinct suffixes. -/
namespace Pinwheel.Collective.Revival

open Inhibit

variable {ι : Type} {g xs ys : List ι} {x y i j : ι} {u : Command ι}
  {s : States ι} {w v : List (Command ι)} {f : ι → ι} {enable : Bool}

def exits (g : List ι) : List (Command ι) → List (Live ι)
  | [] => []
  | _::w => if 2 ≤ w.length then run g empty w :: exits g w else []

def Targets (g : List ι) (f : ι → ι) (ys : List ι) :=
  ys.Nodup ∧ ∀ y, y ∈ ys ↔ ∃ x ∈ g, f x ≠ x ∧ f x = y

theorem exits_size (g : List ι) (w : List (Command ι)) :
    (exits g w).length = w.length-2 := by
  induction w
  · rfl
  · rename_i u w ih
    rw [exits]
    split <;> simp [ih] <;> omega

variable [DecidableEq ι]

theorem recovery (ne : y ≠ x) (done : run g empty w = hot y) :
    2 ≤ w.length := by
  cases w
  · have := congrFun done y
    simp [run,hot,empty] at this
  · rename_i u w
    cases w
    · have := congrFun done x
      simp [run,hot,lose,full,Ne.symm ne] at this
    · simp

theorem changed (hx : x ∈ g) (ne : y ≠ x)
    (on : data w) (done : run g (hot x) w = hot y) : hot y ∈ exits g w := by
  induction w
  · exact absurd (inject done).symm ne
  rename_i u w ih
  simp only [data,List.mem_cons,forall_eq_or_imp] at on
  rw [run] at done
  rcases two hx on.1 with same|gone
  · rw [same] at done
    have mem := ih on.2 done
    have := List.length_pos_of_mem mem
    rw [exits_size] at this
    simp [exits,show 2 ≤ w.length by omega,mem]
  · rw [gone] at done
    simp [exits,recovery ne done,done]

theorem lower (h : Targets g f ys) (solves : Implements g f w)
    (nonempty : ys ≠ []) : ys.length+2 ≤ w.length := by
  have sub : ys.map hot ⊆ exits g w := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    obtain ⟨x,hx,ne,rfl⟩ := (h.2 y).mp hy
    exact changed hx ne solves.1 (solves.2 x hx)
  have nd : (ys.map hot).Nodup := List.Pairwise.map hot (fun _ _ ne eq => ne (inject eq)) h.1
  have hi := List.Nodup.length_le_of_subset nd sub
  rw [exits_size,List.length_map] at hi
  have p : 0 < ys.length := by simp [List.length_pos_iff,nonempty]
  omega

end Pinwheel.Collective.Revival
