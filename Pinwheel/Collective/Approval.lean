import Pinwheel.Collective.ApprovalMask
import Pinwheel.Collective.CountWire

/-! A second, independent approval of the A edges changes the exact
duration complexity of parity from seven positions to eight. -/
namespace Pinwheel.Collective.Triangle.Approval

variable {k a : Nat} {f e p q : Encoder k} {d : Nat → Bool}

def finish (v x y z : BitVec k) := 337+5*k+pop (v &&& (x &&& y &&& z))

def Solves (f e p q : Encoder k) (d : Nat → Bool) :=
  ∀ z x y w, d (finish (f z) (e x) (p y) (q w)) = tri (z &&& x) y w

def offered (v x y z : BitVec k) : Duration.Rows 4 k :=
  fun i j => atBit (if i = 0 then v else if i = 1 then x else if i = 2 then y else z) j

theorem atLeastEight (ok : Solves f e p q d) : 8 ≤ k := by
  apply Classical.byContradiction
  intro no
  have short : k ≤ 7 := by omega
  apply Approved.impossible (f := fun v => (f v).setWidth 7) (e := fun x => (e x).setWidth 7)
    (p := fun y => (p y).setWidth 7) (q := fun z => (q z).setWidth 7)
    (d := fun n => d (337+5*k+n))
  intro v x y z
  rw [← BitVec.setWidth_and, ← BitVec.setWidth_and, ← BitVec.setWidth_and, widen _ short]
  exact ok v x y z

theorem code : Solves left left middle right (fun t => odd (excess 8 t)) := by
  intro v x y z
  have literal : ∀ v x, left v &&& left x = left (v &&& x) := by decide +kernel
  rw [finish, ← BitVec.and_assoc, ← BitVec.and_assoc, literal]
  simp [excess, ← show ∀ a b c : BitVec 8, joint a b c = pop (a &&& b &&& c) by intros; rfl,
    (check _ _ _).2.1, (check _ _ _).1]

theorem optimum : (∃ f e p q : Encoder k, ∃ d, Solves f e p q d) ↔ 8 ≤ k := by
  constructor
  · rintro ⟨_, _, _, _, _, ok⟩
    exact atLeastEight ok
  intro le
  refine ⟨fun x => (left x).setWidth k, fun x => (left x).setWidth k,
    fun x => (middle x).setWidth k, fun x => (right x).setWidth k,
    fun t => odd (excess k t), ?_⟩
  intro v x y z
  rw [finish, ← BitVec.setWidth_and, ← BitVec.setWidth_and, ← BitVec.setWidth_and, widen _ le]
  simpa only [finish, excess, Nat.add_sub_cancel_left] using code v x y z

theorem measured (v x y z : BitVec k) :
    Duration.count (Duration.columns (offered v x y z)) = pop (v &&& (x &&& y &&& z)) := by
  have eq (j : Fin k) : Duration.all (Duration.column (offered v x y z) j) =
      atBit (v &&& (x &&& y &&& z)) j := by
    rw [Bool.eq_iff_iff]
    simp [Duration.all, Duration.column, offered, Fin.forall_fin_succ, atBit, and_assoc]
  unfold Duration.count Duration.columns
  erw [← List.countP_map (f := Duration.all) (p := id)]
  simp only [List.map_ofFn, Function.comp_def, eq]
  rfl

theorem session {u : Duration.Group 4 a 0 {}} {v x y z : BitVec k}
    (launch : Duration.Launch u 91 337 (Duration.columns (offered v x y z))) (i : Fin 4) :
    Duration.Fell (u.node i) 91 (finish v x y z) := by
  rw [finish, ← measured]
  exact (Duration.cardinality launch i).1

end Pinwheel.Collective.Triangle.Approval
