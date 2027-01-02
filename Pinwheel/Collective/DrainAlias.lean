import Pinwheel.Collective.DrainClock

/-! All ambiguities in the phase classification already arise
at one public length and one pair of public credit budgets. -/
namespace Pinwheel.Collective.Feedback.Drain

open Weight (charge)

def test (i : Row) : Nat :=
  let words : Vector Nat 36 := #v[
    8278, 1453, 1306, 66229, 66211, 529836,
    83636, 526506, 529688, 11624, 4237524, 4237525,
    10402, 529832, 529834, 668996, 4212048, 4212049,
    529684, 529685, 92808, 66210, 33900200, 33900201,
    83216, 83217, 4238660, 4238661, 4238672, 11601,
    4238674, 4237472, 4237473, 4237476, 271201600, 271201601]
  words[i.val]

def sample (i : Row) := header ++ digits 29 (test i)

def Attains (w : List Bool) (i : Row) (l r : Nat) :=
  w.length = 33 ∧ run first w = Index.entry i.val ∧
    charge false first w + l = 29 ∧ charge true first w + r = 16 ∧ 1 ≤ l ∧ 1 ≤ r

def Known (xs : List Row) :=
  ∀ i ∈ xs, ∀ j ∈ xs, ∀ l r m n v w, Attains v i l r → Attains w j m n →
    time i l r = time j m n → i = j ∧ l = m ∧ r = n

def Checked (i : Row) :=
  Index.path 0 29 (test i) = i.val ∧
    2 + Weight.bill false 0 (digits 29 (test i)) + low i = 29 ∧
    2 + Weight.bill true 0 (digits 29 (test i)) + high i = 16
deriving Decidable

variable {xs : List Row}

theorem fixed (checked : ∀ i, Checked i) (i : Row) :
    Attains (sample i) i (low i) (high i) := by
  obtain ⟨land,c,e⟩ := checked i
  obtain ⟨cl,er,_⟩ := share i
  unfold Attains sample
  rw [Feedback.append,Weight.charge_append,Weight.charge_append,launched,
    ← (Index.follow 0 29 (test i)).2,show (0 : Digit).val = 0 from rfl,land]
  rw [Weight.counted (by decide : 0 < 36)] at c e
  refine ⟨?_,rfl,c,e,cl,er⟩
  simp [header,digits]

theorem price (ok : Correct) {b : Lookup} (table : Fits b)
    (checked : ∀ i, Checked i) : Known xs ↔ Separate xs := by
  constructor
  · intro good i a j c eq
    have same : time i (low i) (high i) = time j (low j) (high j) := by
      rw [(share i).2.2,(share j).2.2,eq]
    exact (good i a j c _ _ _ _ _ _ (fixed checked i) (fixed checked j) same).1
  intro sep i a j c l r m n v w hv hw
  obtain ⟨_,_,_,_,pl,pr⟩ := hv
  obtain ⟨_,_,_,_,pm,pn⟩ := hw
  exact (readable ok table).mpr sep i a j c l r m n pl pr pm pn

open Cycle Program.StreamingReady PairClock

theorem observation {t a : Nat} {p d : Program} {h : Pair a p d} (ok : Correct)
    (checked : ∀ i, Checked i) (cfg : Config p d) (i : Row)
    (left : Armed c h.left t 0) (right : Armed e h.right t 0) (go : Wired h t true)
    (line : Symbols h (t+4) (sample i))
    (cl : (h.left.state (t+2)).remaining.toNat = 29)
    (er : (h.right.state (t+2)).remaining.toNat = 16)
    (idle : Clear h (t+136) 81) :
    Observed h (t+136) (59+key i) (70+key i) := by
  obtain ⟨len,land,u,v,pl,pr⟩ := fixed checked i
  have cut := ready left right go line (cl.trans u.symm) (er.trans v.symm) pl pr
  rw [len,land,show t+4+4*33 = t+136 by omega] at cut
  have out := predicts ok i pl pr
  rw [(share i).2.2] at out
  have le : key i < 12 := Nat.mod_lt _ (by decide)
  exact measure cfg cut idle out (by omega)

end Pinwheel.Collective.Feedback.Drain
