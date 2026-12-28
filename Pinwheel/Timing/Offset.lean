import Pinwheel.Timing.Reserve

/-! How far can register edits replace an external launch offset?
A row holds the minimum projected input hold and the available setup
over all paths to this register, after the target reserves. Internal
holds and the latest admissible launch are checked separately. A common
offset moves the early input only, leaving the input maximum unchanged.
Private edit prices are simultaneous net effects, including rerouting. -/
namespace Pinwheel.Timing.Offset

open Pinwheel.Timing.Closure Pinwheel.Timing.Reserve

/-- An extra launch offset improves the projected hold on every register. -/
def withLaunch (policy : Effect → Prop) (d : Int) (actual : Effect) : Prop :=
  ∃ e, policy e ∧ actual = ⟨e.early + d, e.late⟩

def works (policy : Effect → Prop) (d : Int) (p : Margin) : Prop :=
  ∃ e, withLaunch policy d e ∧ ∀ x, e.Covers p x → x.Meets 0

theorem works_iff (policy : Effect → Prop) (d : Int) (p : Margin) :
    works policy d p ↔ ∃ e, policy e ∧ -d ≤ p.hold + e.early ∧ e.late ≤ p.setup := by
  simp only [works, ← Margin.robust, Window.accepts_iff, Margin.window, withLaunch, and_assoc,
    ← exists_and_right]
  rw [exists_comm]
  simp [exists_and_left]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  omega

/-- Even freely chosen delays have to leave the late paths enough room.
This is an assumed cost floor, not a law about physical delay cells. -/
def price (k : Int) (e : Effect) : Prop := 0 ≤ e.early ∧ e.early * k ≤ e.late

theorem price_iff {k : Int} (hk : 0 < k) (d : Int) (p : Margin) :
    works (price k) d p ↔ 0 ≤ p.setup ∧ -d ≤ p.hold + p.setup / k := by
  rw [works_iff]
  refine ⟨fun ⟨e, ⟨early, late⟩, h, s⟩ => ?_, fun ⟨s, h⟩ => ?_⟩
  · exact ⟨Int.le_trans (Int.mul_nonneg early (Int.le_of_lt hk)) (Int.le_trans late s),
      Int.le_trans h (Int.add_le_add_left ((Int.le_ediv_iff_mul_le hk).mpr (Int.le_trans late s)) _)⟩
  · exact ⟨⟨p.setup / k, p.setup⟩, ⟨Int.ediv_nonneg s (Int.le_of_lt hk),
      (Int.le_ediv_iff_mul_le hk).mp (Int.le_refl _)⟩, h, Int.le_refl _⟩

def gain (room : Int) : List Effect → Int
  | [] => 0
  | e :: es => if e.late ≤ room then max e.early (gain room es) else gain room es

theorem listed_iff (d : Int) (p : Margin) (ok : 0 ≤ p.setup) (es : List Effect) :
    works (listed es) d p ↔ -d ≤ p.hold + gain p.setup es := by
  induction es
  all_goals simp_all [works_iff, listed, gain, or_left_comm]
  split <;> omega

theorem all_le (v : Margin → Int) (d : Int) (first : Margin) (rest : List Margin) :
    d ≤ worst v first rest ↔ ∀ p ∈ first :: rest, d ≤ v p := by
  induction rest <;> simp_all [worst, Int.le_min, and_left_comm]

/-- Transform projected input slack once. The same host shift must work
for every pin, but a different delay may be chosen for each register. -/
theorem bound {first : Margin} {rest pins : List Margin}
    (b : Basis (first :: rest) pins) (setup : 0 ≤ worst Margin.setup first rest)
    (policy : Effect → Prop) (d : Int) (score : Margin → Int)
    (one : ∀ p, 0 ≤ p.setup → (works policy d p ↔ -d ≤ score p)) :
    attainable (withLaunch policy d) 0 pins ↔ -worst score first rest ≤ d := by
  rw [b.iff, show -worst score first rest ≤ d ↔ -d ≤ worst score first rest by omega, all_le]
  exact forall_congr' fun p => forall_congr' fun hp => one p ((all_le _ _ _ _).mp setup p hp)

theorem priced {first : Margin} {rest pins : List Margin}
    (b : Basis (first :: rest) pins) (setup : 0 ≤ worst Margin.setup first rest)
    {k : Int} (hk : 0 < k) (d : Int) :
    attainable (withLaunch (price k) d) 0 pins ↔
      -worst (fun p => p.hold + p.setup / k) first rest ≤ d := by
  exact bound b setup (price k) d (fun p => p.hold + p.setup / k)
    fun p hp => (price_iff hk d p).trans (and_iff_right hp)

theorem catalogue {first : Margin} {rest pins : List Margin}
    (b : Basis (first :: rest) pins) (setup : 0 ≤ worst Margin.setup first rest)
    (es : List Effect) (d : Int) :
    attainable (withLaunch (listed es) d) 0 pins ↔
      -worst (fun p => p.hold + gain p.setup es) first rest ≤ d := by
  exact bound b setup (listed es) d (fun p => p.hold + gain p.setup es)
    fun p hp => listed_iff d p hp es

end Pinwheel.Timing.Offset
