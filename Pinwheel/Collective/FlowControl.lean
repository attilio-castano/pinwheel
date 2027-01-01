import Pinwheel.Collective.FlowDirect

/-! Only one obligation remains. The selected data sites must supply
the same answer on the two sides of the sixth slot. -/
namespace Pinwheel.Collective.Flow.Logic

open Duplex Chorus

variable {α : Type}

def pilots (double : Bool) : List (Port α) :=
  if double then [.pilot false,.pilot true] else [.pilot false]

def group (l : List α) (double : Bool) := l.map Port.bit ++ pilots double

def Echoes (l : List α) (r : Rule α) (x : α → Bool) (c : Bool) :=
  join l (contributors r x) = ⟨c,c⟩

variable {l : List α} {double c : Bool} {r : Rule α} {x : α → Bool}

theorem pilot_vote (v : α → Offer) (d short : Bool) (h : (d || short) = true) :
    ∀ u ∈ score short, join (pilots d) (say d v u) = u.fixed := by
  cases d <;> cases short <;> first | contradiction | simp [score,join,pilots,say,fixed,early,late,full,empty,echo]

theorem any_bit (v : α → Offer) (u : Beat) :
    join (l.map Port.bit) (say double v u) = if u.slot == 6 then join l v else empty := by
  by_cases k : u.slot = 6 <;> simp [join,say,speak,k,empty,Function.comp_def]

theorem sixth (short : Bool) (u : Beat) (m : u ∈ score short) (k : u.slot = 6) :
    u.fixed = empty := by
  cases short <;> simp [score] at m <;> grind (splits := 20) [echo]

theorem voices (h : sound double r) (e : Echoes l r x c) :
    Agrees (group l double) (encode (box x)) (predict double r x c) := by
  refine ⟨?_,(prediction h).1⟩
  intro a ha
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp ha
  simp only [role,group,join_append,any_bit,pilot_vote _ _ _ h.1 u m,word]
  by_cases k : u.slot = 6
  · simp [k,sixth _ _ m k,show join l (contributors r x) = ⟨c,c⟩ from e,mix,empty]
  simp [k,mix,empty]

theorem closed (h : sound double r) (e : Echoes l r x c) :
    Realizes (group l double) (box x) (action double r)
      (receipt (encode (box x)) (predict double r x c)) := by
  rw [←schedule (x:=x) (c:=c)]
  apply (voices h e).realizes
  rw [schedule]
  exact aligned

end Pinwheel.Collective.Flow.Logic
