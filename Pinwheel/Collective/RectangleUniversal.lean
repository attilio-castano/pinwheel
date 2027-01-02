import Pinwheel.Collective.RectangleBroadcast

/-! Any list of rectangle groups compiles using one high per label and one last position. -/
namespace Pinwheel.Collective.Rectangle

open Standings (Field Member Column)
variable {j k n : Nat} {ls : List (List Box)} {l : List Box} {x y : Label}
variable {i : Port}
open Listen (bits)
variable {lhs rhs : List (Label → Bool)} {d : Nat}
  {u w : Port → List Checkpoint.Test}
open Program.StreamingReady Pipeline
open Duplex (stop stamp observed)
variable {depth height : Nat} {b0 : Inhibit.Board depth Port} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout} {policy : Skew.Line}
variable {start : Nat}
open Layers (cube member)
open Checkpoint (Test select)
variable {b : Bool} {h : Port → Label → Bool}

def alphabet (n : Nat) := Listen.basis (cube n) ++ [fun _ => false]

def survey (n : Nat) (h : Port → Label → Bool) (i : Port) :=
  Checkpoint.ask false :: select ((cube n).map (h i)) false

def job (n : Nat) (x y : Label) :=
  issue (alphabet n) (alphabet n)
    (survey n (leftTest question)) (survey n (rightTest question)) x y

def prefixCost (n : Nat) := 1 + 2*(2^n+3)

theorem askEach :
    Side n (2^n+2) ((fun _ => b)::alphabet n) h (survey n h) := by
  refine ⟨?_,?_,?_⟩
  · simp [alphabet,Listen.basis,card]
  · intro i
    simp [survey,select,card]
  intro i x a
  have l : (bits (Listen.basis (cube n)) x).length = ((cube n).map (h i)).length :=
    by simp [bits,Listen.basis]
  have e := (Checkpoint.selectLaw (b:=false) (ds:=[false]) l).1
  simp [Checkpoint.accepted,member,a] at e
  apply Bool.eq_iff_iff.mpr
  rw [survey,earlier rfl]
  simpa [accepted,bits,alphabet,Checkpoint.ask] using e

theorem priceJob : (job n x y).length = prefixCost n := by
  rw [job,issueSize rfl]
  simp [alphabet,Listen.basis,card,prefixCost]

theorem universal (px : x.length = n) (py : y.length = n)
    (v : Checkpoint.Connected b0 (wiring ls) meter rx (oddAt (prefixCost n)) start
      (job n x y) (groups 0 ls.length)) :
    Cadence.Sample rx (start+1) (arrive start (prefixCost n) ls x y) (read ls x y = true) := by
  rw [←priceJob (x:=x) (y:=y)] at v ⊢
  exact broadcast (lhs:=alphabet n) (rhs:=alphabet n) (askEach (b:=true))
    (askEach (b:=false)) px py v

theorem resources :
    (wiring ls).length = offers ls+3 ∧
    (Checkpoint.extend (job n x y) (groups 0 ls.length)).length = prefixCost n+ls.length ∧
    (wiring ls).Nodup := by
  exact ⟨portsNeeded,by simp [Checkpoint.extend,priceJob,groups],uniquePorts⟩

end Pinwheel.Collective.Rectangle
