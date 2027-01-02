import Pinwheel.Collective.PoolingThreshold

/-! The only strict implication among the raw bits is that
an approval entails its own demand. This fixes every shared wire. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}
variable {w : I → Nat}
variable {u v : Key n k m} {g : Key n k m → Mark w}

def request (u : Key n k m) : Key n k m := (u.1,u.2.1,none)

def Under (a b : Mark w) := a.1 = b.1 ∧ a.2.val < b.2.val

theorem deny.active (two : 2 ≤ k) (u : Key n k m) :
    Active (fun i b => (i,b,none) ≠ u) := by
  intro j
  exact ⟨twist u.2.1 two,fun eq => twist.diff _ two (congrArg (fun z : Key n k m => z.2.1) eq)⟩

theorem deny.has (two : 2 ≤ k) (diff : u ≠ v) (miss : request u ≠ v) :
    Pooling.has (deny v) u := by
  rcases u with ⟨i,b,_|a⟩
  · exact ⟨active two _,diff⟩
  exact ⟨active two _,miss,diff⟩

theorem Recover.on (h : Recover (expand w e) g) (yes : has x u) :
    (g u).2.val < e x (g u).1 := by
  apply (expand.on _).mp
  rcases u with ⟨i,b,_|a⟩
  · exact (h.demand (x.live yes)).mpr yes
  exact (h.approval (x.includes yes)).mpr yes

theorem Recover.off (h : Recover (expand w e) g) (two : 2 ≤ k) (u : Key n k m) :
    e (deny u) (g u).1 ≤ (g u).2.val := by
  apply Nat.le_of_not_gt
  intro yes
  have notHere := excluded.mp (incl.refl (deny u))
  have on := (expand.on _).mpr yes
  apply notHere
  rcases u with ⟨i,b,_|a⟩
  · apply (h.demand _).mp on
    intro j
    obtain ⟨c,notB⟩ := deny.active two (i,b,none) (m := m) j
    exact ⟨c,deny.active two _,notB⟩
  exact (h.approval (x := deny (i,b,some a)) (i := i) (b := b) ⟨deny.active two _,by simp⟩).mp on

theorem Recover.under (h : Recover (expand w e) g) (two : 2 ≤ k) (lt : Under (g v) (g u)) :
    request u = v ∧ u ≠ v := by
  obtain ⟨wire,rank⟩ := lt
  have diff : u ≠ v := by rintro rfl; omega
  refine ⟨?_,diff⟩
  apply byContradiction
  intro miss
  have rise := h.on (deny.has two diff miss)
  have below := h.off two v
  have eq := congrArg (e (deny v)) wire
  omega

theorem Under.compare {s t : Mark w} (same : s.1 = t.1) (diff : s ≠ t) :
    Under s t ∨ Under t s := by
  rcases s with ⟨l,x⟩
  rcases t with ⟨l',y⟩
  change l = l' at same
  subst l'
  have ne : x ≠ y := by rintro rfl; contradiction
  simp only [Under,true_and]
  omega

theorem Recover.three (h : Recover (expand w e) g) (two : 2 ≤ k) (all : Function.Surjective g)
    (l : I) : w l ≤ 2 := by
  apply Nat.le_of_not_gt
  intro tall
  obtain ⟨a,ha⟩ := all ⟨l,⟨0,by omega⟩⟩
  obtain ⟨b,hb⟩ := all ⟨l,⟨1,by omega⟩⟩
  obtain ⟨c,hc⟩ := all ⟨l,⟨2,tall⟩⟩
  have first := h.under two (u := b) (v := a) (by rw [ha,hb]; exact ⟨rfl,by simp⟩)
  have last := h.under two (u := c) (v := b) (by rw [hb,hc]; exact ⟨rfl,by simp⟩)
  apply first.2
  rw [←first.1,←last.1]
  rfl

theorem Recover.wires (h : Recover (expand w e) g) (two : 2 ≤ k) (inj : Function.Injective g) :
    Function.Injective (fun z : Point n k m => (g (approve z)).1) := by
  intro x y same
  by_cases eq : approve x = approve y
  · rcases x with ⟨i,b,a⟩; rcases y with ⟨j,c,d⟩; simpa [approve] using eq
  rcases Under.compare same (fun match' => eq (inj match')) with u|v
  · have := (h.under two u).1; simp [approve,request] at this
  have := (h.under two v).1
  simp [approve,request] at this

end Pinwheel.Collective.Pooling
