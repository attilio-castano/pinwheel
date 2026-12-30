import Pinwheel.Collective.PoolingLaw

/-! Relabel each row independently. The path tests still
need distinct binary coordinates. With three labels there
is a relabelling avoiding any specified pair of demands. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}
variable {u v : Key n k m} {l : I} {two : 2 ≤ k}
variable {f : Fin n → Fin k → Fin k} {j : Fin n} {c : Fin k}

def Mirrors (f : Fin n → Fin k → Fin k) := ∀ i b, f i (f i b) = b

def via (two : 2 ≤ k) (f : Fin n → Fin k → Fin k) (i : Fin n) (b : Fin k) :=
  fun j => f j (route i (f i b) two j)

def trial (two : 2 ≤ k) (f : Fin n → Fin k → Fin k) : Key n k m → Plan n k m
  | (i,b,none) => atom (via two f i b) _
  | (i,b,some a) => probe two (i,b,some a)

theorem Mirrors.hit (h : Mirrors f) (two : 2 ≤ k) (u : Key n k m) : has (trial two f u) u := by
  rcases u with ⟨i,b,_|a⟩
  · exact (atom.ask _).mpr (by simp [via,route,h i b])
  exact engaged two (i,b,some a)

theorem Mirrors.track (h : Mirrors f) (yes : via two f i b j = c) :
    route i (f i b) two j = f j c := by
  rw [←yes]
  exact (h j _).symm

theorem Mirrors.unique (h : Mirrors f) (left : has (trial two f u) v)
    (right : has (trial two f v) u) : u = v := by
  rcases u with ⟨i,b,_|a⟩ <;> rcases v with ⟨j,c,_|o⟩
  · have l := h.track ((atom.ask (via two f i b) (m := m)).mp left)
    have r := h.track ((atom.ask (via two f j c) (m := m)).mp right)
    have eq : (i,f i b,none) = ((j,f j c,none) : Key n k m) :=
      probe.unique two ((atom.ask _).mpr l) ((atom.ask _).mpr r)
    simp only [Prod.mk.injEq] at eq
    grind [Mirrors]
  · exact False.elim (atom.off (via two f i b) left)
  · exact False.elim (atom.off (via two f j c) right)
  exact probe.unique two left right

def trade (u v t : Fin k) : Fin k := if t = u then v else if t = v then u else t

theorem trade.back (u v t : Fin k) : trade u v (trade u v t) = t := by
  unfold trade
  split <;> grind

theorem route.still {s : Fin n} {a : Fin k} (before : i.val ≤ j.val)
    (high : (route s a two i).val = 2) : (route s a two j).val = 2 := by
  unfold route at *
  split at high
  · rw [if_pos (by omega)]; exact high
  unfold twist at high
  split at high <;> simp at high

theorem avoid (three : 3 ≤ k) (before : i.val < j.val) (b c : Fin k) :
    ∃ f : Fin n → Fin k → Fin k, Mirrors f ∧
      ∀ s a, via (by omega) f s a i = b → via (by omega) f s a j ≠ c := by
  let f : Fin n → Fin k → Fin k :=
    fun t => if t = i then trade b ⟨2,three⟩ else trade c ⟨0,by omega⟩
  have h : Mirrors f := by intro t x; dsimp [f]; split <;> exact trade.back _ _ _
  refine ⟨f,h,?_⟩
  intro s a l r
  have left : (f i b).val = 2 := by simp [f,trade]
  have right : (f j c).val = 0 := by simp [f,trade,show j ≠ i by omega]
  rw [←h.track l] at left
  rw [←h.track r] at right
  have := route.still (Nat.le_of_lt before) left
  omega

end Pinwheel.Collective.Pooling
