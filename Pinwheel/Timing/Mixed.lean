import Pinwheel.Timing.Clock

/-! Independent wire choices and different reserves for different timing tests.
Each link names the same two pin transitions in all three extractions. Delay
and check values, corner pairing and path coverage are external inputs. -/
namespace Pinwheel.Timing.Mixed

open Pinwheel.Timing.Closure Pinwheel.Timing.Propagation

structure Link where
  src : Nat
  dst : Nat
  a : Span
  b : Span
  c : Span

def Link.arc (e : Link) : Arc := ⟨e.src, e.dst, (e.a.hull e.b).hull e.c⟩

/-- A different wire model can contribute at every step. -/
inductive Walk (net : List Link) : Nat → Int → Prop where
  | launch : Walk net 0 0
  | step {e t d} (used : e ∈ net) (previous : Walk net e.src t)
      (delay : e.a.has d ∨ e.b.has d ∨ e.c.has d) : Walk net e.dst (t + d)

theorem enclose {e : Link} {d : Int} (h : e.a.has d ∨ e.b.has d ∨ e.c.has d) :
    e.arc.delay.has d := by
  simp only [Link.arc, Span.hull, Span.has] at h ⊢
  omega

theorem transfer {net : List Link} {v : Nat} {time : Int} (h : Walk net v time) :
    Arrives (net.map Link.arc) v time := by
  induction h
  case launch => exact .origin
  case step e t d used _ valid ih => exact .step (arc := e.arc) (List.mem_map_of_mem used) ih (enclose valid)

/-- Every path with locally chosen delays fits the same checked table. -/
theorem covered {net : List Link} {v : Nat} {time : Int} {table : Table}
    (ok : check (net.map Link.arc) table = true) (h : Walk net v time) :
    Covers table v time :=
  check_sound _ _ ok (transfer h)

/-- Each endpoint charge may also come from a different model.
The launch and capture suffixes vary independently. Their common
segment has one value, which can be different for the next path. -/
theorem path {worst : Clock.Constraints} {data clock shared : Span} {d k : Int}
    (arrives : data.has d) (captures : clock.has k)
    (p h s : Int) (hc : h ≤ worst.hold) (sc : s ≤ worst.setup) :
    let bound := Clock.margin worst (shared.add data) (shared.add clock) shared
    bound.hold ≤ (p + d) - (p + k) - worst.uncertainty - h ∧
    bound.setup ≤ worst.period + (p + k) - (p + d) - worst.uncertainty - s := by
  have raw := Clock.sound worst data clock shared p d k arrives captures
  omega

structure Test where
  before : Margin
  reserve : Nat

def Test.debit (t : Test) : Margin :=
  ⟨t.before.hold - t.reserve, t.before.setup - t.reserve⟩

theorem Test.fit (t : Test) (g : Nat) (e : Effect) :
    (t.debit.window g).accepts e = true ↔
      ∀ after, e.Covers t.before after → after.Meets (t.reserve + g) := by
  rw [← Margin.robust, Window.accepts_iff, Window.accepts_iff]
  simp only [Margin.window, debit]
  omega

/-- One choice across all cases with different reserves. The common
extra guard can be zero. Coverage includes all net effects on that pin. -/
theorem fit (first : Test) (rest : List Test) (g : Nat) (e : Effect) :
    (joint g first.debit (rest.map Test.debit)).accepts e = true ↔
      ∀ t ∈ first :: rest, ∀ after, e.Covers t.before after → after.Meets (t.reserve + g) := by
  rw [joint_robust, ← List.map_cons]
  simp only [List.forall_mem_map, ← Test.fit]
  simp only [Margin.robust]

end Pinwheel.Timing.Mixed
