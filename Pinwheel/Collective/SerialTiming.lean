import Pinwheel.Collective.SerialPaths

/-! Integer ps at the macro cut, with a 25 ps reserve per check.
TX_CLK leads the nominal sampling edge by 'lead' ps on the raw pin.
The PHY itself is earlier by 'clock' ps. Negative error is early.
Only relative time enters the calculation. -/
namespace Pinwheel.Collective.Five.Serial

/-- Raw input low at the preceding tick, high here and low two ticks
later. The tick immediately following the high is deliberately free. -/
def captures (lead width : Int) : Prop :=
  -20000 - 659 + 25 ≤ -lead ∧ -lead ≤ -3253 - 25 ∧
  -659 + 25 ≤ width - lead ∧ width - lead ≤ 40000 - 3253 - 25

theorem lock (lead : Int) :
    (∀ w : Int, 20000 ≤ w → w ≤ 30000 → captures lead w) ↔
    3278 ≤ lead ∧ lead ≤ 20634 := by
  refine ⟨fun h => ?_, fun bounds w lo hi => ?_⟩
  · have test := h 20000 (by decide) (by decide)
    unfold captures at test
    omega
  unfold captures
  omega

/-- ARM is already held low. A single change before tick 0, held
through the input window at that tick, suffices. -/
theorem arm (lead : Int) :
    (-20000 - 443 + 25 ≤ -lead ∧ -lead ≤ -2697 - 25) ↔
    2722 ≤ lead ∧ lead ≤ 20418 := by
  omega

/-- The active bit starts three core periods before the nominal
PHY observation, with first possible change a period after it.
For a hypothetical shift add whole periods to both endpoints.
External data paths have a nonnegative minimum delay. -/
def sees (shift lead clock out error : Int) : Prop :=
  (shift - 3)*20000 + 4762 + out + 24700 + 25 ≤ -lead - clock + error ∧
  -lead - clock + error + 25 ≤ (shift + 1)*20000 + 1181

/-- k counts PHY periods after the final alignment rise. Include
an idle observation before and after the 576 enabled rises. -/
def robust (a b shift : Int) (c o jitter drift : Nat) : Prop :=
  ∀ k : Nat, 2 ≤ k → k ≤ 579 →
    ∀ lead : Int, a ≤ lead → lead ≤ b →
    ∀ clock : Nat, clock ≤ c → ∀ out : Nat, out ≤ o →
    ∀ err : Int, -↑(jitter + k * drift) ≤ err → err ≤ ↑(jitter + k * drift) →
      sees shift lead clock out err

/-- Exact for the specified uncertainty box and common rounded costs.
The constraints on different observations need not be independent
for the sufficient direction. -/
theorem budget (a b shift : Int) (c o j d : Nat) (ordered : a ≤ b) :
    robust a b shift c o j d ↔
    b + c + o + (↑(j + 579*d) : Int) + 20000*shift ≤ 30513 ∧
      (↑(j + 579*d) : Int) ≤ 21156 + a + 20000*shift := by
  refine ⟨fun ok => ?_, fun h k _ upper lead lo hi clock hc out ho err early late => ?_⟩
  · have required := ok 579 (by decide) (by decide)
    have front := (required b ordered (by omega) c (by omega) o (by omega) (-↑(j + 579*d)) (by omega) (by omega)).1
    have back := (required a (by omega) ordered 0 (by omega) 0 (by omega) (↑(j + 579*d)) (by omega) (by omega)).2
    omega
  have bound := Nat.mul_le_mul_right d upper
  unfold sees
  omega

theorem full_range (c o j d : Nat) :
    robust 3278 20634 0 c o j d ↔ c + o + j + 579*d ≤ 9879 := by
  rw [budget _ _ _ _ _ _ _ (by decide)]
  omega

/-- Which whole-clock shifts can support the entire lock interval? -/
theorem choices (i : Int) (c o j d : Nat) :
    robust 3278 20634 i c o j d ↔
    (i = 0 ∧ c + o + j + 579*d ≤ 9879) ∨
    (i = -1 ∧ c + o + j + 579*d ≤ 29879 ∧ j + 579*d ≤ 4434) := by
  rw [budget _ _ _ _ _ _ _ (by decide)]
  omega

/-- Setup and hold against actual path credits, in the graph's
units. The rounded envelope may rule out a viable single path. -/
def stable (p : Path) (shift lead clock out err : Int) : Prop :=
  ((shift - 3)*20000 + out + 24700 + 25)*100000000 + p.setup ≤
    (-lead - clock + err)*100000000 ∧
  (-lead - clock + err + 25)*100000000 ≤ (shift + 1)*20000*100000000 + p.hold

theorem output {i a c o e : Int} (ok : sees i a c o e)
    (p : Paths) (mem : p ∈ paths) :
    stable p.data i a c o e ∧ stable p.enable i a c o e := by
  have both := (limits p mem).2.2
  simp only [within, Bool.and_eq_true, decide_eq_true_eq] at both
  unfold sees at ok
  unfold stable
  omega

def inputValid (p : Path) (lead width : Int) : Prop :=
  (-20000 + 25)*100000000 - p.hold ≤ -lead * 100000000 ∧
  -lead * 100000000 + p.setup ≤ -25 * 100000000 ∧
  25 * 100000000 - p.hold ≤ (width - lead)*100000000 ∧
  (width - lead - 40000 + 25)*100000000 + p.setup ≤ 0

theorem input (a w : Int) (entry : 3278 ≤ a ∧ a ≤ 20634)
    (lo : 20000 ≤ w) (hi : w ≤ 30000) (p : Paths) (mem : p ∈ paths) :
    inputValid p.clock a w := by
  have cover := (limits p mem).1
  simp only [within, Bool.and_eq_true, decide_eq_true_eq] at cover
  have pulse := (lock a).mpr entry w lo hi
  unfold captures at pulse
  unfold inputValid
  omega

theorem armInput (a : Int) (entry : 2722 ≤ a ∧ a ≤ 20418)
    (p : Paths) (mem : p ∈ paths) :
    (-20000 + 25)*100000000 - p.arm.hold ≤ -a * 100000000 ∧
      -a * 100000000 + p.arm.setup ≤ -25 * 100000000 := by
  have cover := (limits p mem).2.1
  simp only [within, Bool.and_eq_true, decide_eq_true_eq] at cover
  omega

theorem boundary :
    robust 3278 20634 0 2000 2000 89 10 ∧
    ¬robust 3278 20634 0 2000 2000 90 10 ∧
    robust 3278 20634 (-1) 7000 7000 300 7 ∧
    ¬robust 3278 20634 (-1) 0 0 0 8 := by
  simp only [choices]
  decide +kernel

end Pinwheel.Collective.Five.Serial
