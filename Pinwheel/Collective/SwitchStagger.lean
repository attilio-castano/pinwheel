import Pinwheel.Collective.SwitchWait

/-! Every independent bill is achievable on the identity, simultaneously and in minimum nonempty length. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {qs : List (Option Nat)} {δ g : Nat → Nat}

def stagger (δ : Nat → Nat) : Nat → List Nat → List Frame
  | a, [] => [fill a]
  | a, i :: is => match δ i with
    | 0 => stagger δ a is
    | t+1 => wait a i t ++ stagger δ i is

structure Dues (K a : Nat) (xs : List Nat) (δ : Nat → Nat) (w : List Frame) : Prop where
  size : w.length = (xs.map δ).sum + 1
  enter : Leads K w none (some a) 0
  bill : ∀ i ∈ xs, Maps K w i i (δ i)
  free : ∀ i, i ∉ xs → Maps K w i i 0

theorem Dues.zero (h : Dues K a xs δ w) (free : δ i = 0) (fresh : i ∉ xs) :
    Dues K a (i :: xs) δ w := by
  refine ⟨by simp [free,h.size],h.enter,?_,fun j hj => h.free j (by simp at hj; exact hj.2)⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl | old
  · rw [free]; exact h.free _ fresh
  · exact h.bill _ old

theorem Dues.next (h : Dues K i xs δ w) (lt : a < i) (hi : i < K) (fresh : i ∉ xs)
    (unused : a ∉ xs) (cost : δ i = t+1) : Dues K a (i :: xs) δ (wait a i t ++ w) := by
  have no : a ∉ xs → Leads K (wait a i t ++ w) none (some a) 0 :=
    fun hm => (wait_return t lt hi).seq (h.free a hm)
  refine ⟨?_,?_,?_,?_⟩
  · simp [wait,cost,h.size]; omega
  · exact no unused
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | old
    · rw [cost]
      exact (wait_send K t lt).seq h.enter
    · have ne : j ≠ i := fun eq => fresh (eq ▸ old)
      simpa using (wait_still K a t ne).seq (h.bill j old)
  · intro j hj
    simp at hj
    exact (wait_still K a t hj.1).seq (h.free j hj.2)

theorem staggered (δ : Nat → Nat) (lt : (a :: xs).Pairwise (· < ·))
    (hi : ∀ i ∈ a :: xs, i < K) : Dues K a xs δ (stagger δ a xs) := by
  induction xs generalizing a
  · have low := hi a (by simp)
    rw [stagger]
    exact ⟨rfl,by simp [Leads,SelfClock.run,step,fill_hit low,skip],by simp,
    fun j _ => by simp [Maps,Leads,SelfClock.run,step,fill,skip]⟩
  rename_i i xs ih
  rw [List.pairwise_cons,List.pairwise_cons] at lt
  have fresh : i ∉ xs := fun h => Nat.lt_irrefl i (lt.2.1 i h)
  have unused : a ∉ xs := fun h => Nat.lt_irrefl a (lt.1 a (by simp [h]))
  rw [stagger]
  cases h : δ i
  · have old := ih (a:=a) (List.pairwise_cons.mpr
      ⟨fun j hj => lt.1 j (by simp [hj]),lt.2.2⟩) (by simp at hi ⊢; exact ⟨hi.1,hi.2.2⟩)
    exact old.zero h fresh
  · have old := ih (a:=i) (List.pairwise_cons.mpr lt.2) (by simp at hi ⊢; exact hi.2)
    exact old.next (lt.1 i (by simp)) (hi _ (by simp)) fresh unused h

theorem optimal_wait (δ : Nat → Nat) (n : Nat) :
    ∃ w : List Frame, Dues (n+1) 0 (List.range' 1 n) δ w ∧
      ∀ l, (∀ i ∈ List.range' 1 n, Maps (n+1) l i i (δ i)) → 0 < l.length →
      w.length ≤ l.length := by
  have sorted : (0 :: List.range' 1 n).Pairwise (· < ·) := by
    simpa [List.range'_succ] using List.pairwise_lt_range' (s:=0) (n:=n+1)
  have bound : ∀ i ∈ 0 :: List.range' 1 n, i < n+1 := by
    simp; omega
  have h := staggered δ sorted bound
  refine ⟨_,h,?_⟩
  intro l use pos
  have inj : ((List.range' 1 n).map id).Nodup := by
    simpa using List.nodup_range' (s:=1) (n:=n)
  have lo := bill (g:=id) use inj
  rw [h.size]
  omega

end Pinwheel.Collective.Switch
