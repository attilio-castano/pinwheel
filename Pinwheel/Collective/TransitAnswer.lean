import Pinwheel.Collective.TransitCode

/-! From individual owner bits and Ready executions to a decision
about every jointly permitted complete path. -/
namespace Pinwheel.Collective.Transit

open Program.StreamingReady Pipeline
open Feedback.Drain (Fell)
open Remoteness (Bits)
open Alignment (Provider Duplex pin strobe)
open Feedback.PairClock (pack)
open Strobe

variable {V E : Type} {bus t f i j n k m : Nat}
open Classical

open Meeting Crossing
open Crossing.Layers

variable {I : Type} {g : Layout m n I} {h d : Nat}
open Link

variable {lane : Link m n I → Lane bus} {node : Link m n I → Chip bus}
    {tx : Provider bus} {bits : Bits Nat}

def Watches (node : E → Chip bus) (tx : Provider bus) (t k : Nat) :=
  Monitor node tx (fun _ => True) t k

def saysYes (tx : Provider bus) (t k : Nat) := !received tx t (k-1)

theorem Circuit.product (run : Circuit node lane (source g) initial t k)
    {p q w : List (Control I)} (left : Lead lane p) (right : Join lane q)
    (a : Load w p) (b : Load w q) (l : p.length = k) (r : q.length = k)
    (positive : 0 < k) (sends : Sends tx t (k+1) bits) (reads : Watches node tx t k) :
    saysYes tx t k ↔ Layout.answer (g.exec (Layout.start m n) p q) := by
  rw [saysYes,run.read sends reads (j := k-1) (by omega),Nat.sub_add_cancel positive]
  rw [Link.active g,left.exec right a b l r]

theorem Circuit.answer (run : Circuit node lane (source g) initial t (Layout.clock h d))
    (full : g.Covers h) (pos : 0 < h) (depth : 0 < d) (x y : (rings m n d).Offer)
    (left : Lead lane (g.compile h d x)) (right : Join lane (g.compile h d y))
    (sends : Sends tx t (Layout.clock h d+1) bits) (reads : Watches node tx t (Layout.clock h d)) :
    saysYes tx t (Layout.clock h d) ↔ (rings m n d).succeeds x y := by
  have positive : 0 < Layout.clock h d := Nat.mul_pos depth (by omega)
  have eq := run.product left right (Layout.compile.load g h d x) (Layout.compile.load g h d y)
    (Layout.compile.size g h x) (Layout.compile.size g h y) positive sends reads
  exact eq.trans (full.correct pos x y)

abbrev Pin := Link 15 16 Layout.Lane

theorem panel {w : Pin → Lane bus} {chips : Pin → Chip bus}
    (run : Circuit chips w (source Layout.board) initial t 96)
    (x y : Layers.test.Offer)
    (left : Lead w (Layout.code x)) (right : Join w (Layout.code y))
    (e : Pin) (reads : Watches chips (w e).leader t 96) :
    ((!received (w e).leader t 95) ↔ Layers.test.succeeds x y) ∧
    (∀ c : Layers.test.Dialog, Layers.test.Solves c → Both c → 5761 ≤ Conversation.Tree.depth c) := by
  have full : Layout.board.Covers 4 := Layout.blocks.cover (by decide) (by decide +kernel)
  exact ⟨Circuit.answer (g := Layout.board) (d := 12) run full (by decide) (by decide)
    x y left right (run.ports e).leader reads,Layers.common.2⟩

end Pinwheel.Collective.Transit
