/-! One-fault worlds on arbitrary shared wires. Give each voter
access to the full past for now. True denotes a sink or an observed
low, never an actively driven high. -/
namespace Pinwheel.Collective.Seven.Record

abbrev Voter := Fin 7
abbrev Votes := Voter → Bool
abbrev State (W : Type) := W → Bool
abbrev Log (W : Type) := List (State W)

structure Net (W : Type) where
  writes : Voter → W → Prop
  send : Voter → Bool → Log W → State W
  read : Voter → Bool → Log W → Bool

variable {W : Type}

namespace Net

variable (p : Net W)

def Low (x : Votes) (h : Log W) (i : Voter) (w : W) : Prop :=
  p.writes i w ∧ p.send i (x i) h w = true

/-- Any honest sink is visible. A low needs one honest sink or a
wire the faulty device can drive. Actions on different wires are free. -/
def Step (x : Votes) (j : Voter) (h : Log W) (s : State W) : Prop :=
  ∀ w, ((∃ i, i ≠ j ∧ p.Low x h i w) → s w = true) ∧
    (s w = true → p.writes j w ∨ ∃ i, p.Low x h i w)

inductive Allows (x : Votes) (j : Voter) : Log W → Prop
  | start : Allows x j []
  | next {h s} : Allows x j h → p.Step x j h s → Allows x j (s :: h)

structure Works (n : Nat) : Prop where
  agree : ∀ x j h, p.Allows x j h → h.length = n →
    ∀ i k, i ≠ j → k ≠ j → p.read i (x i) h = p.read k (x k) h
  valid : ∀ x j h, p.Allows x j h → h.length = n →
    ∀ b, (∀ i, i ≠ j → x i = b) → ∀ i, i ≠ j → p.read i (x i) h = b

def uniform (b : Bool) : Votes := fun _ => b
def odd (i : Voter) (b : Bool) : Votes := fun k => if k = i then b else !b

def Held (w : W) (h : Log W) := ∀ s ∈ h, s w = true

/-- Anyone in the intersection of the driver sets could have
introduced the same extra lows. -/
noncomputable def row (x : Votes) (h : Log W) (extra : W → Prop) : State W := by
  classical
  exact fun w => decide (extra w ∨ ∃ i, p.Low x h i w)

noncomputable def run (x : Votes) (extra : W → Prop) : Nat → Log W
  | 0 => []
  | t+1 => let h := run x extra t; p.row x h extra :: h

variable {p} {x : Votes} {j i k : Voter} {h : Log W} {w : W}
  {n : Nat} {extra : W → Prop} {b : Bool}

theorem run_length (p : Net W) (x extra n) : (p.run x extra n).length = n := by
  induction n <;> simp_all [run]

theorem run_ok (p : Net W) (x n) (sub : ∀ u, extra u → p.writes j u) :
    p.Allows x j (p.run x extra n) := by
  induction n
  · exact .start
  apply Allows.next (by assumption)
  intro u
  simp only [row, decide_eq_true_eq]
  grind

theorem run_low (p : Net W) (x n) (want : extra w) : Held w (p.run x extra n) := by
  induction n <;> simp_all [Held,run,row]

/-- The local record cannot distinguish any two legal histories
in which the specified wire stays low and the local bit stays b. -/
def Blind (p : Net W) (n : Nat) (i : Voter) (b : Bool) (w : W) : Prop :=
  ∀ ⦃x y j k h g⦄, p.Allows x j h → p.Allows y k g →
    h.length = n → g.length = n → i ≠ j → i ≠ k → x i = b → y i = b →
    Held w h → Held w g → p.read i b h = p.read i b g

def Victim (p : Net W) (n : Nat) (i : Voter) (b : Bool) (j : Voter) : Prop :=
  i ≠ j ∧ ∃ w, p.writes j w ∧ p.Blind n i b w

theorem Blind.forces (loss : p.Blind n i b w) (ok : p.Works n)
    (yes : p.Allows x j h) (len : h.length = n) (good : i ≠ j)
    (vote : x i = b) (able : p.writes j w) (low : Held w h) :
    p.read i (x i) h = b := by
  have act := p.run_ok (uniform b) n (extra := fun v => v = w)
    (j := j) (fun v eq => eq.symm ▸ able)
  have same := loss yes act len (run_length ..) good good vote rfl low
    (p.run_low _ _ (extra := fun v => v = w) rfl)
  rw [vote, same]
  exact ok.valid _ _ _ act (run_length ..) b (fun _ _ => rfl) i good

theorem Victim.exclusive (a : p.Victim n i false j) (c : p.Victim n k true j)
    (ok : p.Works n) : i = k := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨left, u, w1, l⟩ := a
  obtain ⟨right, v, w2, r⟩ := c
  have act := p.run_ok (odd k true) n (extra := p.writes j) (j := j) (fun _ h => h)
  have zero := l.forces ok act (run_length ..) left (by simp [odd,ne]) w1 (p.run_low _ _ w1)
  have one := r.forces ok act (run_length ..) right (by simp [odd]) w2 (p.run_low _ _ w2)
  exact Bool.false_ne_true (zero.symm.trans
    ((ok.agree _ _ _ act (run_length ..) i k left right).trans one))

theorem Works.outvoted (ok : p.Works n)
    (left : p.Allows (odd i b) i h) (right : p.Allows (odd i b) j h)
    (good : i ≠ j) (len : h.length = n) : p.read i b h = !b := by
  obtain ⟨m, hi, hj⟩ := (show ∀ i j : Voter, ∃ k, k ≠ i ∧ k ≠ j by decide +kernel) i j
  have vote := ok.valid _ _ _ left len (!b) (fun k ne => by simp [odd,ne]) m hi
  have agree := ok.agree _ _ _ right len i m good hj
  simpa [odd] using agree.trans vote

/-- Both writers can force the same low. The transcript cannot
identify which one did it, even to an observer with all past inputs. -/
theorem Blind.noSelf (loss : p.Blind n i b w) (ok : p.Works n)
    (able : p.writes j w) (good : i ≠ j) : ¬p.writes i w := by
  intro self
  have a := p.run_ok (odd i b) n (extra := fun v => v = w)
    (j := i) (fun v eq => eq.symm ▸ self)
  have c := p.run_ok (odd i b) n (extra := fun v => v = w)
    (j := j) (fun v eq => eq.symm ▸ able)
  have win := loss.forces ok c (run_length ..) good (by simp [odd]) able
    (p.run_low _ _ (extra := fun v => v = w) rfl)
  have lose := ok.outvoted a c good (run_length ..)
  simp only [odd, if_true] at win
  cases b <;> simp_all

end Net

end Pinwheel.Collective.Seven.Record
