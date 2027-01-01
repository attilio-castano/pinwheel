import Pinwheel.Collective.SwitchReturn

/-! Exactly when elapsed periods admit a two-sided inverse, up to a fixed shift. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {qs : List (Option Nat)} {δ g : Nat → Nat}
  {F G : Nat → Nat}

theorem return_price (ok : Within n g) (act : Forward n G)
    (undo : Cancels n b (extend n g δ) G) (hi : i ∈ labels n) :
    G (g i) % (n+1) = i ∧ δ i + fee (g i) i ≤ b := by
  have eq := undo i hi 0
  rw [copies _ _ hi,act.period _ (ok i hi)] at eq
  simp only [Nat.add_zero] at eq
  have lt := Nat.lt_succ_of_le (label.mp hi).2
  have a := congrArg (· % (n+1)) eq
  simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt] at a
  have d := congrArg (· / (n+1)) eq
  simp only [Nat.add_mul_div_right _ _ (by omega : 0 < n+1),Nat.div_eq_of_lt lt] at d
  have h : fee (g i) i ≤ G (g i) / (n+1) := by
    rw [← ahead_iff (ok i hi)]
    have on := Nat.mod_add_div' (G (g i)) (n+1)
    rw [a] at on
    rw [on]
    exact act.ahead _ (ok i hi)
  exact ⟨a,by omega⟩

theorem undo_iff (ok : Within n g) :
    (∃ w G, Acts n w G ∧ Cancels n b (extend n g δ) G ∧ Cancels n b G (extend n g δ)) ↔
    ((labels n).map g).Nodup ∧ ∀ i ∈ labels n, δ i + fee (g i) i ≤ b := by
  constructor
  · rintro ⟨w,G,exec,undo,_⟩
    have h := fun i hi => return_price ok exec.forward undo (i:=i) hi
    refine ⟨?_,fun i hi => (h i hi).2⟩
    apply List.pairwise_map.mpr
    have nd : (labels n).Nodup := List.nodup_range'
    apply List.Pairwise.imp_of_mem _ nd
    intro i j hi hj ne eq
    apply ne
    rw [← (h i hi).1,eq,(h j hj).1]
  · rintro ⟨inj,pay⟩; exact reversible ok inj pay

end Pinwheel.Collective.Switch
