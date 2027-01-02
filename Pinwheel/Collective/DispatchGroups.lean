import Pinwheel.Collective.DispatchSets

/-! A Cartesian family of invitations. Every group sends at least one worker. -/
namespace Pinwheel.Collective.Dispatch

variable {n b k s m q u v : Nat} {h : 0 < b} {i j : Fin (2^b-1)}

def inside (i : Fin (2^b-1)) : Pool b := fun j =>
  Admit.words b (plusOne i) j != Admit.words b ⟨0,Nat.two_pow_pos b⟩ j

theorem inside_here (i : Fin (2^b-1)) : ∃ j, inside i j = true := by
  apply Classical.byContradiction
  intro h
  have z : plusOne i = ⟨0,Nat.two_pow_pos b⟩ := by
    apply Admit.words_inj b
    funext j
    have p := fun w => h ⟨j,w⟩
    simpa [inside] using p
  have z' := congrArg Fin.val z
  simp [plusOne] at z'

theorem inside_unique (e : inside i = inside j) : i = j := by
  have a : plusOne i = plusOne j := by
    apply Admit.words_inj b
    funext t
    have w := congrFun e t
    simp only [inside] at w
    cases y : Admit.words b ⟨0,Nat.two_pow_pos b⟩ t <;> simp [y] at w <;> exact w
  simpa [Fin.ext_iff,plusOne] using a

abbrev Block (k b : Nat) := Fin ((2^b-1)^(k+1))

def members (h : 0 < b) (z : Block k b) : Fin (k+1) → Fin (2^b-1) :=
  (bundle (k+1) _ (units h)).get z

def group (h : 0 < b) (z : Block k b) : Pool ((k+1)*b) := fun t =>
  inside (members h z (firstIndex h t)) (secondIndex h t)

noncomputable def chosen (h : 0 < b) (z : Block k b) (i : Fin (k+1)) :=
  cat i (Classical.choose (inside_here (members h z i)))

variable {z w : Block k b}

theorem distinct_chosen : Function.Injective (chosen h z) := by
  intro i j e
  have p := congrArg (firstIndex h) e
  simpa only [chosen,(indices h _ _).1] using p

theorem included (i : Fin (k+1)) : group h z (chosen h z i) = true := by
  unfold group chosen
  rw [(indices h _ _).1,(indices h _ _).2]
  exact Classical.choose_spec (inside_here _)

theorem group_inj (p : group h z = group h w) : z = w := by
  have e : members h z = members h w := by
    funext i
    apply inside_unique
    funext j
    have l := congrFun p (cat i j)
    simpa only [group,(indices h i j).1,(indices h i j).2] using l
  have d := congrArg (bundle (k+1) _ (units h)).put e
  simpa only [members,Codes.put_get] using d

noncomputable def grouped (h : 0 < b) (z : Block k b) : Fleet ((k+1)*b) k :=
  ⟨group h z,chosen h z,distinct_chosen,included⟩

theorem many_blocks (h : 0 < b) : Unique (k:=k) (grouped h) := by
  exact fun {_ _} e => group_inj (h:=h) e

theorem attainable {T : Forum ((k+1)*b) s} (hb : 0 < b) (hs : 0 < s) (e : Answers T k) :
    (2^b-1)^(k+1)*(2^s-1)^(k+1) ≤ 2^T.depth := by
  exact Nat.le_trans (volume hs (many_blocks hb) e) T.size

end Pinwheel.Collective.Dispatch
