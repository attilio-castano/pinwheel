import Pinwheel.Collective.MeetingControl

/-! Fold any even number of crossings. Switch directions on the same
board, without resetting the orientation or reading back between layers. -/
namespace Pinwheel.Collective.Meeting

open Crossing
open Classical

variable {m n t f j k i a b h l d r s : Nat}
variable {I : Type}
open Crossing.Layers

namespace Layout

variable {g : Layout m n I}

def clock (h d : Nat) := d*(h+h)

def compile (g : Layout m n I) (h : Nat) : (d : Nat) → (rings m n d).Offer → List (Control I)
  | 0, _ => []
  | d+1, x =>
    (g.compile h d x.1.1 ++ g.schedule (clock h d) h x.1.2 h) ++
      (g.flip.schedule (clock h d+h) h x.2 h).map Control.flip

def start (m n : Nat) : Rail m n := ⟨fun _ => True,fun _ => False⟩

def finish (g : Layout m n I) (h : Nat) (x y : (rings m n d).Offer) :=
  g.exec (start m n) (g.compile h d x) (g.compile h d y)

def answer (r : Rail m n) := (∃ i, r.a i) ∨ ∃ i, r.b i

theorem clock.succ (h d : Nat) : clock h (d+1) = clock h d+h+h := by
  simp [clock,Nat.succ_mul,Nat.add_assoc]

theorem compile.size (g : Layout m n I) (h : Nat) (x : (rings m n d).Offer) :
    (g.compile h d x).length = clock h d := by
  induction d
  · simp [compile,clock]
  rename_i d ih; rw [compile,List.length_append,List.length_append,List.length_map,
    schedule.length,schedule.length,ih,clock.succ]

theorem finish.next (g : Layout m n I) (h : Nat) (x y : (rings m n (d+1)).Offer) :
    g.finish h x y =
      let f := clock h d
      let r := g.finish h x.1.1 y.1.1
      let s := g.drive f h x.1.2 y.1.2 r h
      (g.flip.drive (f+h) h x.2 y.2 s.flip h).flip := by
  simp only [finish,compile]
  rw [exec.append (by simp only [List.length_append,compile.size,schedule.length])]
  rw [exec.append (by rw [compile.size,compile.size]),exec.reverse,run,run]

theorem Covers.stored (full : g.Covers h) (pos : 0 < h)
    (x y : (rings m n d).Offer) : (g.finish h x y).Holds (clock h d) ((rings m n d).visit x y) := by
  induction d
  · exact ⟨fun _ => Iff.rfl,fun _ z => z⟩
  rename_i d ih; rw [finish.next,clock.succ]
  have first := full.product pos (ih x.1.1 y.1.1) x.1.2 y.1.2
  exact full.flip.product pos first x.2 y.2

theorem Covers.correct (full : g.Covers h) (pos : 0 < h)
    (x y : (rings m n d).Offer) :
    answer (g.finish h x y) ↔ (rings m n d).succeeds x y := by
  obtain ⟨ready,empty⟩ := full.stored pos x y; constructor
  · rintro (⟨i,hit⟩|⟨i,hit⟩)
    · exact ⟨_,(ready i).mp hit⟩
    exact False.elim (empty i hit)
  rintro ⟨v,hit⟩; obtain ⟨i,rfl⟩ := addr.reaches (clock h d) v
  exact Or.inl ⟨i,(ready i).mpr hit⟩

def board := blocks 15 16 60 4

/-- Same problem and space of private inputs as the serial lower bound. -/
def code (x : Layers.test.Offer) := board.compile 4 12 x

theorem fast (x y : Layers.test.Offer) :
    (code x).length = 96 ∧ (code y).length = 96 ∧
      (answer (board.exec (start 15 16) (code x) (code y)) ↔ Layers.test.succeeds x y) := by
  have full : board.Covers 4 := blocks.cover (by decide) (by decide +kernel)
  exact ⟨compile.size _ _ x,compile.size _ _ y,full.correct (d := 12) (by decide) x y⟩

end Layout

end Pinwheel.Collective.Meeting
