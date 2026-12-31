import PinwheelWitness.Carry
import PinwheelWitness.Comparison
import PinwheelWitness.Five
import PinwheelWitness.FiveMeter
import PinwheelWitness.FiveFour
import PinwheelWitness.FeedbackMinimum
import PinwheelWitness.Choice
import PinwheelWitness.DrainChecks
import PinwheelWitness.CoverageRate
import PinwheelWitness.Retry
import PinwheelWitness.Product
import PinwheelWitness.I2CRead

/-! Witnesses that conditional protocol theorems are not vacuous: concrete
scenarios that satisfy every hypothesis. They replay long executions in the
kernel, so they are kept out of the default `Pinwheel` build and checked by
`scripts/check-witness.py`. -/
