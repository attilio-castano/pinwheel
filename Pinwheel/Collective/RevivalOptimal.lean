import Pinwheel.Collective.RevivalReload

/-! The whole transformation monoid in minimum data slots, also controlled by a common input. -/
namespace Pinwheel.Collective.Revival

open Inhibit

variable {ι : Type} {g xs ys : List ι} {x y i j : ι} {u : Command ι}
  {s : States ι} {w v : List (Command ι)} {f : ι → ι} {enable : Bool}
  [DecidableEq ι] {a b c : Option ι}

def table (g : List ι) (f : ι → ι) (enable : Bool) :=
  let ys := destinations g f
  if ys.isEmpty then [] else schedule f enable none none ys

def cost (k : Nat) := if k = 0 then 0 else k+2

def closed (g : List ι) (f : ι → ι) := ∀ x ∈ g, f x ∈ g

theorem size (f : ι → ι) (enable : Bool) (a b : Option ι) (ys : List ι) :
    data (schedule f enable a b ys) ∧ (schedule f enable a b ys).length = ys.length+2 := by
  induction ys generalizing a b
  · simp [schedule,data,mask]
  · rename_i y ys ih
    obtain ⟨on,len⟩ := ih b (some y)
    rw [schedule]
    refine ⟨?_,by simp [len]⟩
    intro u mem
    rcases List.mem_cons.mp mem with rfl|tail
    · rfl
    · exact on u tail

theorem table_size (g : List ι) (f : ι → ι) (enable : Bool) :
    data (table g f enable) ∧
    (table g f enable).length = cost (destinations g f).length := by
  unfold table
  cases e : destinations g f
  · simp [data,cost]
  · rename_i y ys
    simpa [cost] using size f enable none none (y::ys)

theorem passive (g : List ι) (f : ι → ι) :
    Implements g id (table g f false) := by
  refine ⟨(table_size g f false).1,?_⟩
  intro x hx
  unfold table
  dsimp only
  split
  · rfl
  · exact inert hx (.inl rfl) _ _

theorem active (inside : closed g f) :
    Implements g f (table g f true) := by
  refine ⟨(table_size g f true).1,?_⟩
  intro x hx
  obtain ⟨h,ok⟩ := order g f
  simp only [table]
  by_cases fixed : f x = x
  · rw [fixed]
    split
    · rfl
    · exact inert hx (.inr (.inl fixed)) _ _
  have mem := (h.2 (f x)).mpr ⟨x,hx,fixed,rfl⟩
  have ne : destinations g f ≠ [] := fun e => by simp [e] at mem
  simp only [List.isEmpty_iff,if_neg ne]
  exact route hx (inside x hx) fixed mem ok (by simp) (by simp)

theorem optimal (inside : closed g f) :
    Implements g f (table g f true) ∧ Implements g id (table g f false) ∧
    (table g f true).length = (table g f false).length ∧
    ∀ w, Implements g f w → (table g f true).length ≤ w.length := by
  refine ⟨active inside,passive g f,?_,?_⟩
  · rw [(table_size _ _ _).2,(table_size _ _ _).2]
  · intro w ok
    rw [(table_size _ _ _).2]
    by_cases h : destinations g f = []
    · simp [h,cost]
    · rw [cost,if_neg (by simpa using h)]
      exact lower (order g f).1 ok h

end Pinwheel.Collective.Revival
