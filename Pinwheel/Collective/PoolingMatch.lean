import Pinwheel.Collective.PoolingStack

/-! At minimum wire and threshold counts simultaneously,
every wire belongs to one approval, at its highest threshold.
Each demand pairs with exactly one approval in that cell. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}
variable {w : I → Nat}
variable {u v : Key n k m} {g : Key n k m → Mark w}

def wire (g : Key n k m → Mark w) (s : Point n k m) := (g (approve s)).1

structure Matched (g : Key n k m → Mark w) (first : Fin n → Fin k → Fin m) : Prop where
  separate : Function.Injective (wire g)
  all : Function.Surjective (wire g)
  paired : ∀ i b, Under (g (i,b,none)) (g (i,b,some (first i b)))
  peak : ∀ s, (g (approve s)).2.val + 1 = w (wire g s)
  heights : ∀ i b a, w (wire g (i,b,a)) = if a = first i b then 2 else 1

theorem Recover.onto (h : Recover (expand w e) g) (two : 2 ≤ k) (inj : Function.Injective g)
    (size : Few (fun _ : I => True) (n*k*m)) : Function.Surjective (wire g) := by
  obtain ⟨l,uniq,len,_⟩ := points n k m
  obtain ⟨r,lim,mem⟩ := size
  exact Meeting.onto uniq (fun y => mem y trivial) (by omega) (h.wires two inj)

theorem Recover.matchOne (h : Recover (expand w e) g) (two : 2 ≤ k) (inj : Function.Injective g)
    (onto : Function.Surjective (wire g)) (i : Fin n) (b : Fin k) :
    ∃ a, Under (g (i,b,none)) (g (i,b,some a)) := by
  obtain ⟨⟨j,c,a⟩,same⟩ := onto (g (i,b,none)).1
  change (g (j,c,some a)).1 = (g (i,b,none)).1 at same
  have diff : g (j,c,some a) ≠ g (i,b,none) := fun t => by have := inj t; simp at this
  rcases Under.compare same diff with up|down
  · have := (h.under two up).1; simp [request] at this
  have eq := (h.under two down).1
  simp [request] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨_,down⟩

theorem Recover.peak (h : Recover (expand w e) g) (two : 2 ≤ k) (all : Function.Surjective g)
    (s : Point n k m) : (g (approve s)).2.val + 1 = w (wire g s) := by
  have lt := (g (approve s)).2.isLt
  unfold wire
  apply Nat.le_antisymm lt
  apply Nat.le_of_not_gt
  intro hi
  obtain ⟨u,atMark⟩ := all ⟨_,⟨(g (approve s)).2.val+1,hi⟩⟩
  have eq := (h.under two (v := approve s) (u := u) (by rw [atMark]; exact ⟨rfl,Nat.lt_succ_self _⟩)).1
  simp [request,approve] at eq

theorem Recover.height (h : Recover (expand w e) g) (two : 2 ≤ k) (inj : Function.Injective g)
    (all : Function.Surjective g) {a' : Fin m} (pair : Under (g (i,b,none)) (g (i,b,some a')))
    (a : Fin m) : w (wire g (i,b,a)) = if a = a' then 2 else 1 := by
  have peak : (g (i,b,some a)).2.val + 1 = w (wire g (i,b,a)) := h.peak two all (i,b,a)
  split
  · rename_i same
    subst a'
    have := h.three two all (wire g (i,b,a))
    have := pair.2
    omega
  rename_i diff
  by_cases low : (g (i,b,some a)).2.val = 0
  · omega
  obtain ⟨u,eq⟩ := all ⟨(g (i,b,some a)).1,⟨0,by have := (g (i,b,some a)).2.isLt; omega⟩⟩
  have under : Under (g u) (g (i,b,some a)) := by rw [eq]; exact ⟨rfl,Nat.pos_of_ne_zero low⟩
  have match' : (i,b,none) = u := (h.under two under).1
  subst u
  have names := h.wires two inj (a₁ := (i,b,a)) (a₂ := (i,b,a')) (under.1.symm.trans pair.1)
  simp [diff] at names

theorem packed (three : 3 ≤ k) (bound : Bounded e w) (ok : Enough e incl accepts)
    (thresholds : Few (fun _ : Mark w => True) (n*k*(m+1)))
    (width : Few (fun _ : I => True) (n*k*m)) :
    ∃ g : Key n k m → Mark w, Function.Injective g ∧ Function.Surjective g ∧
      Recover (expand w e) g ∧ ∃ first, Matched g first := by
  have two : 2 ≤ k := by omega
  obtain ⟨g,inj,all,h⟩ := bound.recover three ok thresholds
  have wires := h.onto two inj width
  obtain ⟨first,pairs⟩ := axiomOfChoice (fun i => axiomOfChoice (h.matchOne two inj wires i))
  exact ⟨g,inj,all,h,first,h.wires two inj,wires,pairs,h.peak two all,
    fun i b a => h.height two inj all (pairs i b) a⟩

end Pinwheel.Collective.Pooling
