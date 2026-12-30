import Pinwheel.Collective.ProductPacking

/-! Renaming adjacent positions in both streams preserves the
product decoder. The search needs only these five involutions. -/
namespace Pinwheel.Collective.Triangle.Search

variable {op : Product} {p q : Side} {f g : Family} {a b : M} {x y : Nat} {i : Fin 5}

def exchange (i : Fin 5) (m : Mask) : Mask := BitVec.ofNat 6 (flip i.val m.toNat)

theorem exchangeNat : ∀ (i : Fin 5) (m : Mask),
    (exchange i m).toNat = flip i.val m.toNat := by
  decide +kernel

theorem involution : ∀ i m, exchange i (exchange i m) = m := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem andExchange : ∀ i m n, exchange i m &&& exchange i n = exchange i (m &&& n) := by
  decide +kernel

end Pinwheel.Collective.Triangle.Search
