import Pinwheel.Collective.AddressExport

/-! Time-addressed read. A scan can read any new function of its
score without the reader learning the score as a number. -/
namespace Pinwheel.Collective.Address

open Classical Program.StreamingReady Pipeline Skew Team
open Strobe hiding hits
open Options (hits)
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}

/-- Stable only on the three samples where the address may be observed. -/
def Table (x : Line) (u : Fin 256) (e n : Nat) (value : Line) :=
  ∀ j, j ≤ n → ∀ i, after u e j+5 ≤ i → i ≤ after u e j+7 → (x i ↔ value j)

def Result (h : Execution bus p) (u : Fin 256) (e k : Nat) (b : Prop) :=
  ∃ i, after u e k+5 ≤ i ∧ i ≤ after u e k+7 ∧
    Capture h (e+1) i (decide b) ∧ ReadBack h i (decide b)

variable {p' : Program} {out : Execution bus p'} {value : Line} {vs : List Volunteer}

structure Port (h : Execution bus p) (out : Execution bus p') (u : Fin 256)
    (e n : Nat) (value : Line) : Prop where
  request : Request out (e+1)
  wire : ∃ x lag, Table x u e n value ∧ Linked out x (quietPin h 1 lag) (e+3)

theorem Port.read (port : Port h out u e n value) (go : Waiting (outputMode flag) h e (k+1) u)
    (flush : Flush h u e) (last : Alignment.Final h e) (fit : k ≤ n) :
    Result out u e k (value k) := by
  obtain ⟨x,lag,data,link⟩ := port.wire
  obtain ⟨i,low,high,hit,miss⟩ := opening go flush last lag
  have seen := take port.request link (by unfold after at low; omega) hit miss
  have same : decide (x i) = decide (value k) := by simp [data k fit i low high]
  rw [same] at seen
  exact ⟨i,low,high,seen,report port.request seen⟩

theorem lookup (board : Network h t u n q vs flag)
    (port : Port h out u (atPlan t u n) n value) :
    Result out u (atPlan t u n) (hits (Full vs q) n) (value (hits (Full vs q) n)) := by
  exact port.read board.scan.remaining board.flush
    (board.live.last.later (Nat.le_add_right _ _)) (Ordinal.countBound _ _)

theorem simultaneous {p'' : Program} {out' : Execution bus p''}
    (board : Network h t u n q vs flag) (reader : Reader h out' t u n flag)
    (port : Port h out u (atPlan t u n) n value) :
    Answer h t (atPlan t u n) u (hits (Full vs q) n) ∧
    (∃ j, First (Full vs q) n j ∧ Selection out' t u j) ∧
    Result out u (atPlan t u n) (hits (Full vs q) n) (value (hits (Full vs q) n)) := by
  obtain ⟨count,_,first⟩ := board.response reader
  exact ⟨count,first,lookup board port⟩

end Pinwheel.Collective.Address
