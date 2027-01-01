import Pinwheel.Collective.FlowChoice

/-! Nonadaptive OR queries. The two values of extra must be tracked
together. Upper bounds may use arbitrary labels for their positions. -/
namespace Pinwheel.Collective.Flow.Choice

open Screen
variable {α β γ : Type} {a : Bool} {x x' : Mask α} {y y' : Mask β}
  {P : Rule α} {Q : Rule β} {m n : Nat} {extra : Bool}

abbrev Offers (α γ : Type) := α → Bool → γ → Bool

def bus (P : Rule α) (p : Offers α γ) (x : Mask α) (j : γ) :=
  P.jobs.any (fun i => p i (x i) j)

def Tells (P : Rule α) (extra : Bool) (p : Offers α γ) (l : List γ) :=
  ∀ ⦃x y⦄, (∀ j ∈ l, bus P p x j = bus P p y j) → Local P extra x y

def Price (P : Rule α) (m : Nat) :=
  ∀ ⦃γ : Type⦄ (extra : Bool) (p : Offers α γ) (l : List γ), Tells P extra p l →
    ∃ x, (extra = false → P.jobs.any x = true) ∧
      m + extra.toNat ≤ l.countP (bus P p x)

variable {p : Offers (α ⊕ β) γ} {l : List γ}

theorem wire {j : γ} :
    bus (join a P Q) p (Sum.elim x y) j =
      (bus P (p ∘ Sum.inl) x j || bus Q (p ∘ Sum.inr) y j) := by
  exact group_any

theorem Tells.second (h : Tells (join a P Q) extra p l) :
    Tells Q extra (p ∘ Sum.inr) l := by
  intro w v e
  apply Local.second (P:=P) (a:=a)
  apply h
  intro j m
  rw [wire,wire,e j m]

theorem Tells.first (h : Tells (join a P Q) extra p l)
    (u : extra = false → Q.jobs.any y = true) :
    Tells P a (p ∘ Sum.inl) (l.filter (fun j => !bus Q (p ∘ Sum.inr) y j)) := by
  intro w v e
  apply Local.first (Q:=Q) (y:=y) (extra:=extra) _ u
  apply h
  intro j m
  rw [wire,wire]
  cases s : bus Q (p ∘ Sum.inr) y j
  · rw [e j (by simp [m,s])]
  simp

theorem charge (f g : γ → Bool) :
    l.countP (fun j => f j || g j) =
      (l.filter (fun j => !g j)).countP f + l.countP g := by
  induction l
  · rfl
  rename_i j l ih
  cases c : f j <;> cases d : g j <;> simp [c,d,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem Price.add (r : Price P m) (s : Price Q n) (a : Bool) :
    Price (join a P Q) (m+n+a.toNat) := by
  intro γ extra p l h
  obtain ⟨y,u,q⟩ := s extra _ _ h.second
  obtain ⟨x,_,d⟩ := r a _ _ (h.first u)
  refine ⟨Sum.elim x y,fun h => by simp only [active,u h,Bool.or_true],?_⟩
  have c : bus (join a P Q) p (Sum.elim x y) =
      fun j => bus P (p ∘ Sum.inl) x j || bus Q (p ∘ Sum.inr) y j := funext fun _ => wire
  rw [c,charge]
  omega

theorem Price.bound {f : Offers α γ} (r : Price P m) (h : Tells P extra f l) :
    m + extra.toNat ≤ l.length := by
  obtain ⟨x,_,d⟩ := r _ _ _ h
  exact Nat.le_trans d List.countP_le_length

theorem zero (P : Rule α) : Price P 0 := by
  intro γ extra p l h
  cases extra
  · exact ⟨everybody,fun _ => P.all,Nat.zero_le _⟩
  have a : ∃ x, l.countP (bus P p x) ≠ 0 := by
    apply Classical.byContradiction
    intro u
    simp at u
    have e := h (x:=nobody) (y:=everybody) fun j m =>
      (u _ j m).trans (u _ j m).symm
    have z := e.2 rfl
    rw [P.all] at z
    simp [nobody] at z
  obtain ⟨x,d⟩ := a
  exact ⟨x,by simp,Nat.pos_of_ne_zero d⟩

end Pinwheel.Collective.Flow.Choice
