import Std

/-! The rows on which an arbitrary question can still depend. Restricting the
possible failures can permanently make other rows irrelevant. -/
namespace Pinwheel.Collective.Query

open Classical

variable {A : Type} {n k m : Nat}

abbrev Rows (n : Nat) := Fin n → Prop

def Sub (p q : Rows n) := ∀ i, p i → q i

def cap (p q : Rows n) : Rows n := fun i => p i ∧ q i

def flipAt (p : Rows n) (i : Fin n) : Rows n := fun j => j = i ∨ p j

def matters (f : Rows n → A) (s : Rows n) : Rows n :=
  fun i => ∃ p q, Sub p s ∧ Sub q s ∧ (∀ j, j ≠ i → (p j ↔ q j)) ∧ f p ≠ f q

variable {p q s t : Rows n} {f : Rows n → A} {i j : Fin n}

theorem Sub.rfl (s : Rows n) : Sub s s := by
  exact fun _ h => h

theorem Sub.trans (a : Sub p q) (b : Sub q s) : Sub p s := by
  exact fun i h => b i (a i h)

theorem Sub.anti (a : Sub p q) (b : Sub q p) : p = q := by
  exact funext fun i => propext ⟨a i,b i⟩

theorem matters.mono (f : Rows n → A) (st : Sub s t) : Sub (matters f s) (matters f t) := by
  rintro i ⟨p,q,a,b,c,d⟩
  exact ⟨p,q,a.trans st,b.trans st,c,d⟩

theorem matters.on (h : matters f s i) : s i := by
  obtain ⟨p,q,a,b,c,d⟩ := h
  apply byContradiction
  intro no
  apply d
  congr 1
  funext j
  by_cases eq : j = i
  · subst j; exact propext ⟨fun u => False.elim (no (a i u)),fun u => False.elim (no (b i u))⟩
  exact propext (c j eq)

theorem matters.witness (h : matters f s i) :
    ∃ p, Sub p s ∧ ¬ p i ∧ f (flipAt p i) ≠ f p := by
  obtain ⟨p,q,a,b,c,d⟩ := h
  have diff : ¬(p i ↔ q i) := fun same => d (congrArg f (funext fun j => propext
    (if e : j = i then e.symm ▸ same else c j e)))
  by_cases u : p i
  · have v : ¬q i := fun w => diff (iff_of_true u w)
    have eq : flipAt q i = p := by
      funext j
      unfold flipAt
      by_cases e : j = i
      · subst j; simp [u]
      simp [e,c j e]
    exact ⟨q,b,v,eq.symm ▸ d⟩
  have v : q i := byContradiction fun w => diff (iff_of_false u w)
  have eq : flipAt p i = q := by
    funext j
    unfold flipAt
    by_cases e : j = i
    · subst j; simp [v]
    simp [e,c j e]
  exact ⟨p,a,u,eq.symm ▸ Ne.symm d⟩

theorem matters.determine (a : Sub p s) (b : Sub q s)
    (same : ∀ i, matters f s i → (p i ↔ q i)) : f p = f q := by
  let z : Nat → Rows n := fun r i => if i.val < r then q i else p i
  have safe (r : Nat) : Sub (z r) s := by
    intro i y
    unfold z at y
    split at y
    · exact b i y
    exact a i y
  have step (r : Nat) (bound : r < n) : f (z r) = f (z (r+1)) := by
    apply byContradiction
    intro diff
    let i : Fin n := ⟨r,bound⟩
    have fixed (j : Fin n) (ne : j ≠ i) : z r j ↔ z (r+1) j := by
      have : j.val ≠ r := fun eq => ne (Fin.ext eq)
      unfold z
      simp [show (j.val < r+1) = (j.val < r) from propext (by omega)]
    have h := same i ⟨z r,z (r+1),safe r,safe _,fixed,diff⟩
    apply diff
    congr 1
    funext j
    by_cases e : j = i
    · subst j; simpa [z,i] using propext h
    exact propext (fixed _ e)
  have chain (r : Nat) (bound : r ≤ n) : f (z 0) = f (z r) := by
    induction r with
    | zero => rfl
    | succ r ih => exact (ih (by omega)).trans (step r bound)
  have last : z n = q := funext fun i => if_pos i.isLt
  have first : z 0 = p := funext fun _ => if_neg (by omega)
  simpa only [first,last] using chain n (Nat.le_refl n)

theorem matters.crop (a : Sub p s) (f : Rows n → A) : f (cap p (matters f s)) = f p := by
  apply matters.determine (fun j h => a j h.1) a
  intro j live
  exact ⟨And.left,fun y => ⟨y,live⟩⟩

theorem matters.still (h : matters f s i) : matters f (matters f s) i := by
  obtain ⟨p,q,a,b,c,d⟩ := h
  refine ⟨cap p (matters f s), cap q (matters f s),fun _ h => h.2,fun _ h => h.2,?_,?_⟩
  · intro j ne; simp only [cap,c j ne]
  rwa [matters.crop a f,matters.crop b f]

theorem matters.response (same : ∀ p, f (cap p s) = f (cap p t)) :
    Sub (matters f s) (matters f t) := by
  rintro i ⟨p,q,a,b,c,d⟩
  refine ⟨cap p t,cap q t,fun _ h => h.2,fun _ h => h.2,?_,?_⟩
  · intro j ne; simp only [cap,c j ne]
  have left : cap p s = p := Sub.anti (fun _ h => h.1) (fun j h => ⟨h,a j h⟩)
  have right : cap q s = q := Sub.anti (fun _ h => h.1) (fun j h => ⟨h,b j h⟩)
  rwa [← same,← same,left,right]

theorem matters.product {B : Type} {g : Rows n → B} :
    matters (fun p => (f p,g p)) s i ↔ matters f s i ∨ matters g s i := by
  constructor
  · rintro ⟨p,q,a,b,c,d⟩
    by_cases e : f p = f q
    · exact Or.inr ⟨p,q,a,b,c,fun h => d (Prod.ext e h)⟩
    exact Or.inl ⟨p,q,a,b,c,e⟩
  rintro (⟨p,q,a,b,c,d⟩|⟨p,q,a,b,c,d⟩)
  · exact ⟨p,q,a,b,c,fun e => d (congrArg Prod.fst e)⟩
  exact ⟨p,q,a,b,c,fun e => d (congrArg Prod.snd e)⟩

end Pinwheel.Collective.Query
