import Pinwheel.Collective.AdmitPrice

/-! An ordinary two-word guard pair per job returns the answer and the identity of the first blocker. -/
namespace Pinwheel.Collective.Admit

open Inhibit

variable {i j k m n t b : Nat} {e : Graph} {r : Request}
  {g : Group Nat} {h : List Nat} {s : States Nat}

variable {a : Nat} {board : Board a Nat}

structure Decision (e : Graph) (r : Request) (n : Nat) (board : Board a Nat)
    (g : Group Nat) (t : Nat) : Prop where
  transcript : observed board g t (n+1) = decisions e r n ++ [false]
  total : (observed board g t (n+1)).count true = (greedy e r n).length
  stamp : ∀ i ∈ g, fetched (board.d i) (endTX (t+12*(n+1)) n+first e r i n*12+4)
  denied : ∀ i, i < n → r i → i ∉ greedy e r n →
    Cuts e r n i (first e r i n) ∧ ∀ j, Cuts e r n i j → first e r i n ≤ j

theorem solve (here : allJobs g n)
    (sr : ∀ i ∈ g, Prepared (board.r i) relay t n)
    (sd : ∀ i ∈ g, Prepared (board.d i) detector t n)
    (linked : connect board g t (plan e r n))
    (clear : Clear board g (t+12*(n+1)) n) :
    Decision e r n board g t := by
  obtain ⟨cost,size⟩ := capacity e r n
  obtain ⟨_,x,dates⟩ := program (w:=slots e r n) (v:=plan e r n) rfl
    (by rw [cost]; exact sr) (by rw [cost]; exact sd) linked (by rw [cost,size]; exact clear)
  rw [record e r here,size] at x
  rw [size,cost] at dates
  refine ⟨x,?_,?_,?_⟩
  · simp [x,count]
  · intro i key
    have d := dates.detectors i key
    have cap := le e r i n
    rwa [(planBills e r i here).2,show n-(n-first e r i n) = first e r i n by omega] at d
  · intro i lt ask no
    have neq : first e r i n ≠ n := fun eq => no ((self e r lt).mpr ⟨ask,eq⟩)
    have cap := le e r i n
    exact ⟨(earliest e r i n).1 (by omega),(earliest e r i n).2⟩

end Pinwheel.Collective.Admit
