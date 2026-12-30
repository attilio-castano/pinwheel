import Pinwheel.Collective.RelativeData

/-! Decode all lengths by successive differences. This layer uses
the raw pulse model. Follows and Drain specify greedy sampling,
Copy and Releases specify the outgoing pulses. -/
namespace Pinwheel.Collective.Filter.Relative

structure Stage where
  data : Word
  next : Word
  hits : Word
  pin : Word
  tail : Times

def Stage.active (s : Stage) := Gate s.data s.next
def Stage.remaining (s : Stage) (k : Nat) := k-total s.hits (cut k)
def Stage.stop (s : Stage) (k : Nat) := s.tail (s.remaining k)+4

structure Stage.Valid (s : Stage) (x : Word) (k : Nat) : Prop where
  wave : pulse s.data x k
  light : ∀ t, cut k < t → s.data t
  greedy : Follows s.active s.hits k
  send : Copy s.hits s.pin k
  drain : Drain s.active (cut k) (s.remaining k) s.tail
  release : Releases s.pin (cut k) (s.remaining k) s.tail

structure Chain (s : Nat → Stage) (x : Word) (k l : Nat) : Prop where
  start : (s 0).next = fun _ => true
  wire : ∀ i, i+1 < l → Link (s i).pin (s (i+1)).next
  steps : ∀ i, i < l → (s i).Valid x k

variable {s : Nat → Stage} {x : Word} {k l i : Nat}

theorem initial (c : Chain s x k l) : (s 0).active = (s 0).data := by
  funext t
  simp [Stage.active, Gate, c.start]

theorem Chain.wave (c : Chain s x k l) (ok : i < l) :
    pulse (s i).active (window x i) k := by
  induction i
  · rw [initial c, window]; exact (c.steps _ ok).wave
  rename_i i ih
  have le : i < l := by omega
  have hits := record (ih le) (c.steps _ le).greedy
  exact transmit (c.steps _ ok).wave hits (c.steps _ le).send (c.wire i ok)

theorem Chain.budget (c : Chain s x k l) (ok : i < l) :
    (s i).remaining k + tally x k i = k := by
  have clk := (c.steps i ok).greedy
  have hits := count (record (c.wave ok) clk) clk
  have capacity := tally_bound x k i
  unfold Stage.remaining
  rw [hits, ← tally]
  omega

theorem Chain.first (c : Chain s x k l) (ok : 0 < l) :
    (cut k + 5*k + 5 - (s 0).stop k)/5 = tally x k 0 := by
  have eq := c.budget ok
  have d := (c.steps 0 ok).drain
  rw [initial c] at d
  have lo := d.direct (c.steps _ ok).light
  unfold Stage.stop
  omega

theorem Chain.difference (c : Chain s x k l) (pad : x k = false) (ok : i+1 < l) :
    ((s (i+1)).stop k - (s i).stop k - 4)/5 = total (atLeast x i) k := by
  have le : i < l := by omega
  have a := c.steps i le
  have b := c.steps _ ok
  have before := c.budget le
  have after := c.budget ok
  have runs := differences pad i
  unfold Stage.stop
  rw [(a.release.measure a.drain b.drain (c.wire i ok) b.light (by omega)).1]
  omega

theorem Chain.deadline (c : Chain s x k l) (pad : x k = false) (ok : i < l) :
    (s i).stop k + 5*tally x k i ≤ cut k + 5*k + 5 + 5*i := by
  induction i
  · have eq := c.budget ok
    have d := (c.steps 0 ok).drain
    rw [initial c] at d
    have lim := d.direct (c.steps _ ok).light
    unfold Stage.stop
    omega
  rename_i i ih
  have le : i < l := by omega
  have a := c.steps i le
  have b := c.steps (i+1) ok
  have before := c.budget le
  have after := c.budget (i := i+1) ok
  have runs := differences pad i
  have prev := ih le
  have hi := (a.release.measure a.drain b.drain (c.wire i ok) b.light (by omega)).2.2
  change (s (i+1)).stop k + 5*tally x k (i+1) ≤ cut k + 5*k + 5 + 5*(i+1)
  unfold Stage.stop at prev ⊢
  omega

end Pinwheel.Collective.Filter.Relative
