import Pinwheel.Collective.InhibitClear
import Pinwheel.Collective.RevivalRead

/-! Report a bit at an exact cycle from the preloaded guard states. -/
namespace Pinwheel.Collective.Revival

open Inhibit

variable {ι : Type} {g xs ys : List ι} {x y i j : ι} {u : Command ι}
  {s : States ι} {w v : List (Command ι)} {f : ι → ι} {enable : Bool}
  [DecidableEq ι] {a b c : Option ι}

variable {ops : List (Call ι)} {p : ι → Bool} {t n k A : Nat} {board : Board A ι}

omit [DecidableEq ι] in
theorem after (board : Board A ι) (g : List ι) (t n k : Nat) :
    (observed board g t (n+k)).drop n = observed board g (t+12*n) k := by
  induction n generalizing t
  · simp
  · rename_i n ih
    rw [Nat.succ_add]
    simp [observed,ih,Nat.mul_succ,Nat.add_assoc,Nat.add_comm 12]

theorem observe (hx : x ∈ g) (ok : legal g ops)
    (sr : ∀ i ∈ g, Prepared (board.r i) relay t (slots g ops+2))
    (sd : ∀ i ∈ g, Prepared (board.d i) detector t (slots g ops+2))
    (linked : connect board g t (query g x ops p))
    (clear : Clear board g (t+12*(slots g ops+3)) (slots g ops+2)) :
    let summary := play g initial (query g x ops p)
    bus board g (t+12*(slots g ops+1)+4) = p (evaluate x ops) ∧
    Dates board g (t+12*(slots g ops+3)) (slots g ops+2) summary.relayHits summary.detectorHits := by
  obtain ⟨size,bill⟩ := quantity g x ops p
  have endAt : query g x ops p = (seed x :: lowerCalls g ops ++ [test p]) ++ [reset] := by
    simp [query]
  obtain ⟨_,bits,last⟩ := program endAt (by rw [bill]; exact sr) (by rw [bill]; exact sd)
    linked (by rw [size,bill]; exact clear)
  rw [size,bill] at last
  refine ⟨?_,last⟩
  have h := output hx ok p
  rw [←bits,size,show slots g ops + 3 = slots g ops + 1 + 2 by omega,after] at h
  exact (List.cons.inj h).1

end Pinwheel.Collective.Revival
