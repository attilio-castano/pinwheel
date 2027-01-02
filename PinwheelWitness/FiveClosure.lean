import PinwheelWitness.FiveBook

/-! Relabelings are checked at the destination. Every eligible
column is represented, without bounding the word length. -/
namespace Pinwheel.Collective.Five

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
theorem closed : Closed machine book.member := by
  apply Book.whole start (153*2*2*2*2*2*2*2*2*2) (by decide)
  iterate 9 all_goals apply Book.double
  all_goals apply Book.unmask covers
  all_goals
    as_aux_lemma =>
      unfold Book.Masked
      decide +kernel

end Pinwheel.Collective.Five
