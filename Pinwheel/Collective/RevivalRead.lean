import Pinwheel.Collective.RevivalLanguage

/-! One initialization, a sequence of voted maps, a nondestructive test and a blank. -/
namespace Pinwheel.Collective.Revival

open Inhibit

variable {ι : Type} {g xs ys : List ι} {x y i j : ι} {u : Command ι}
  {s : States ι} {w v : List (Command ι)} {f : ι → ι} {enable : Bool}
  [DecidableEq ι] {a b c : Option ι}

def seed (x : ι) := mask id true (some x) none
def test (p : ι → Bool) : Command ι := ⟨true,true,p,fun _ => false⟩

def query (g : List ι) (x : ι) (ops : List (Call ι)) (p : ι → Bool) :=
  (seed x :: lowerCalls g ops) ++ [test p,reset]

variable {ops : List (Call ι)} {p : ι → Bool}

theorem seedAt (hx : x ∈ g) (ok : legal g ops) :
    free (play g initial (seed x :: lowerCalls g ops)).finish = hot (evaluate x ops) := by
  rw [through,run,show free (initial (ι:=ι)) = full by rfl,seed,reload hx]
  exact (execute ok hx).2

theorem read (hx : x ∈ g) (on : free s = hot x) (p : ι → Bool) :
    yes g (test p) s = p x ∧ free (next g (test p) s) = hot x := by
  rw [says,one,on]
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp [reply,test,hot]
    grind
  · unfold act
    simp [membership hx,test]

omit [DecidableEq ι] in
theorem number (g : List ι) (s : States ι) (w : List (Command ι)) :
    (play g s w).words.length = w.length := by
  induction w generalizing s
  · rfl
  · rename_i u w ih
    simp [play,ih]

theorem output (hx : x ∈ g) (ok : legal g ops) (p : ι → Bool) :
    (play g initial (query g x ops p)).words.drop (slots g ops+1) =
      [p (evaluate x ops),false] := by
  have hit := (read (execute ok hx).1 (seedAt hx ok) p).1
  have len := number g initial (seed x :: lowerCalls g ops)
  rw [List.length_cons,(lengths g ops).1] at len
  rw [query,concat]
  simp only [chain,←len,List.drop_left]
  simp only [play] at hit ⊢
  rw [hit,(quiet g _ reset rfl).2.1]

omit [DecidableEq ι] in
theorem total (h : data w) : Inhibit.active w = w.length := by
  unfold Inhibit.active
  exact List.countP_eq_length.mpr h

theorem quantity (g : List ι) (x : ι) (ops : List (Call ι)) (p : ι → Bool) :
    (query g x ops p).length = slots g ops+3 ∧
    Inhibit.active (query g x ops p) = slots g ops+2 := by
  have paid := total (lengths g ops).2
  unfold Inhibit.active at *
  simp [query,paid,(lengths g ops).1,seed,mask,reset,test]

end Pinwheel.Collective.Revival
