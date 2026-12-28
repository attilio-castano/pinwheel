import Pinwheel.Timing.UsefulSkew

/-! Minima after shifting clock leaves. The timer supplies a worst
path per endpoint and launch class. The clock offset is constant
within each class. A class may become critical after translation.
Time units are integers, with no comparison tolerance. -/
namespace Pinwheel.Timing.Shifted

structure Group where
  raw : Int
  launch : Int
  capture : Int

def Group.value (g : Group) (setup : Bool) : Int :=
  if setup then g.raw + g.capture - g.launch else g.raw + g.launch - g.capture

/-- Translate the timing minimum and any other path in that group. -/
theorem within (setup : Bool) (lo raw a b : Int) :
    (Group.mk lo a b).value setup ≤ (Group.mk raw a b).value setup ↔ lo ≤ raw := by
  grind [Group.value]

/-- Before querying individual groups, every path is bounded below by
the unfiltered minimum minus the largest possible adverse shift. For
setup the old winner costs at most its old slack plus capture delay. -/
theorem bounds (lo raw a b peak : Int) (path : lo ≤ raw) (launch : 0 ≤ a) (hi : a ≤ peak) :
    lo - b ≤ (Group.mk raw a b).value false ∧
    lo + b - peak ≤ (Group.mk raw a b).value true ∧
    (Group.mk lo a b).value true ≤ lo + b := by
  grind [Group.value]

def verifies (rows : List Group) (setup : Bool) (m guard omitted : Int) : Bool :=
  decide (max m guard < omitted) && rows.all (fun g => decide (m ≤ g.value setup)) &&
    rows.any (fun g => decide (g.value setup = m))

/-- Each retained score needs a real witness, every path is covered by
a retained group or the omitted lower bound. These are premises about
the timer measurements. The certificate proves the global minimum and
hence both acceptance and rejection at the requested reserve. -/
theorem exact_minimum {α : Type} (slack : α → Int) {rows : List Group} {setup : Bool}
    {m guard omitted : Int}
    (ok : verifies rows setup m guard omitted)
    (witness : ∀ g ∈ rows, ∃ p, slack p = g.value setup)
    (cover : ∀ p, omitted ≤ slack p ∨ ∃ g ∈ rows, g.value setup ≤ slack p) :
    (∃ p, slack p = m) ∧ (∀ p, m ≤ slack p) ∧ (guard ≤ m ↔ ∀ p, guard ≤ slack p) := by
  grind [verifies]

end Pinwheel.Timing.Shifted
