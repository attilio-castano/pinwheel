import PinwheelWitness.FiveFilter

/-! Check the whole graph in portions so reductions can release
temporary terms between batches. -/
namespace Pinwheel.Collective.Five

set_option maxHeartbeats 300000000 in
def book : Book := five_book% 90000 8

theorem records : book.size = 78125 := rfl

theorem start : book.first = true := by
  decide +kernel

end Pinwheel.Collective.Five
