import Pinwheel.Collective.PoolingPairing

/-! A wire ranging from zero to w has w nontrivial lower
thresholds. All of them can be observed as one minimum. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}
variable {w : I → Nat}

abbrev Mark {I : Type} (w : I → Nat) := (l : I) × Fin (w l)

def Bounded (e : Plan n k m → I → Nat) (w : I → Nat) := ∀ x l, e x l ≤ w l

noncomputable def expand (w : I → Nat) (e : Plan n k m → I → Nat)
    (x : Plan n k m) (t : Mark w) := bit (t.2.val < e x t.1)

variable {p q : Plan n k m → Prop}

theorem expand.cap : Levels (expand w e) 2 := by
  intro x l
  unfold expand bit
  split <;> decide

theorem expand.on (t : Mark w) : 1 ≤ expand w e x t ↔ t.2.val < e x t.1 := by
  unfold expand bit
  split <;> simp_all

theorem expand.read (t : Mark w) : Read (expand w e) p t 1 ↔ Read e p t.1 (t.2.val+1) := by
  simp only [Read,expand.on,Nat.lt_iff_add_one_le]

theorem Bounded.enough (h : Bounded e w) (ok : Enough e incl accepts) :
    Enough (expand w e) incl accepts := by
  intro p q ex ey same a b f g
  apply ok p q ex ey _ a b f g
  funext l t
  apply propext
  cases t
  · exact iff_of_true (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  rename_i t
  by_cases small : t < w l
  · have hit := expand.read (e := e) (p := p) (w := w) ⟨l,⟨t,small⟩⟩
    rw [same,expand.read] at hit
    exact hit.symm
  obtain ⟨x,mem⟩ := ex
  obtain ⟨y,seen⟩ := ey
  have := h x l
  have := h y l
  exact iff_of_false (fun on => by have := on x mem; omega) (fun on => by have := on y seen; omega)

theorem Bounded.budget (h : Bounded e w) (two : 2 ≤ k) (ok : Enough e incl accepts)
    (size : Few (fun _ : Mark w => True) r) : n*k*(m+1) ≤ r := by
  exact (decoded2 two).mp ⟨_,_,size,expand.cap,h.enough ok,by simp⟩

theorem Bounded.recover (h : Bounded e w) (three : 3 ≤ k) (ok : Enough e incl accepts)
    (size : Few (fun _ : Mark w => True) (n*k*(m+1))) :
    ∃ g : Key n k m → Mark w, Function.Injective g ∧ Function.Surjective g ∧
      Recover (expand w e) g := by
  exact Pooling.recover three size expand.cap (h.enough ok)

def unfoldWord (w : I → Nat) (s : Signal I) : Signal (Mark w) :=
  fun t v => v = 0 ∨ v = 1 ∧ s t.1 (t.2.val+1)

theorem unfoldWord.view (g : Key n k m → Mark w) :
    Pooling.view g (unfoldWord w (Read e p)) = Pooling.view g (Read (expand w e) p) := by
  simp [Pooling.view,unfoldWord,expand.read]

theorem Bounded.observations (h : Bounded e w) (three : 3 ≤ k) (ok : Enough e incl accepts)
    (size : Few (fun _ : Mark w => True) (n*k*(m+1))) :
    Many (livePair e) ((2^m+1)^(n*k)) := by
  obtain ⟨g,_,_,restore⟩ := h.recover three ok size
  let u : Fin k := ⟨0,by omega⟩
  let v : Fin k := ⟨1,by omega⟩
  let f (s : Sheet n k m) := Read e (fun z => z = pad s u ∨ z = pad s v)
  have dec (s) : view g (unfoldWord w (f s)) = s := by
    unfold f
    rw [unfoldWord.view,restore.pair (pad.live s u) (pad.live s v),pad.merge (by simp [u,v])]
  apply Pairs.distinct (sheets n k m) f
  · exact fun s => ⟨_,_,pad.live s u,pad.live s v,rfl⟩
  intro a b eq
  exact (dec a).symm.trans ((congrArg (fun t => view g (unfoldWord w t)) eq).trans (dec b))

end Pinwheel.Collective.Pooling
