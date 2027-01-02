import Pinwheel.Collective.FlowDateBridge
import Pinwheel.Collective.FlowReturnOverlay

/-! A job may retire on its own vote if it will never be asked to speak again. -/
namespace Pinwheel.Collective.Flow.Return

open Duplex

variable {ι : Type} {g : List ι} {p q : States ι} {w : List (Action ι)}
  {u v : Action ι} {i : ι} {j : Nat}

def retire (u : Action ι) : Action ι :=
  {u with drop := fun i => ⟨(u.drop i).left || u.offer i == .left,
    (u.drop i).right || u.offer i == .right⟩}

/-- No potential speaker appears twice, including on the opposite side. -/
def Once : List (Action ι) → Prop
  | [] => True
  | u::w => (∀ i, ∀ v ∈ w, v.offer i ≠ .silent → u.offer i = .silent) ∧ Once w

def Agree (w : List (Action ι)) (p q : States ι) :=
  ∀ i, ∀ u ∈ w, u.offer i ≠ .silent → p i = q i

theorem Agree.offers (e : Agree (u::w) p q) :
    Duplex.offers (retire u) q = Duplex.offers u p := by
  funext i
  by_cases h : u.offer i = .silent
  · simp [Duplex.offers,retire,h,state]
  simp [Duplex.offers,retire,e i u List.mem_cons_self h]

theorem Agree.vote (e : Agree (u::w) p q) :
    Duplex.vote g (retire u) q = Duplex.vote g u p := by
  simp only [Duplex.vote,e.offers]

theorem Agree.tail (e : Agree (u::w) p q) (y : Once (u::w)) :
    Agree w (next g u p) (next g (retire u) q) := by
  intro i v h a
  unfold next
  rw [e.vote]
  simp [retire,y.1 i v h a,e i v (List.mem_cons_of_mem _ h) a,
    show (Offer.silent == Offer.left) = false by rfl,show (Offer.silent == Offer.right) = false by rfl]

theorem Agree.retired (e : Agree w p q) (y : Once w) :
    (play g q (w.map retire)).words = (play g p w).words ∧
    (play g q (w.map retire)).relayHits = (play g p w).relayHits := by
  induction w generalizing p q
  · exact ⟨rfl,rfl⟩
  rename_i u w ih
  obtain ⟨a,b⟩ := ih (e.tail (g:=g) y) y.2
  simp only [List.map_cons,play,e.vote,a,b,true_and]
  funext i
  simp only [payR,e.offers]

theorem unchanged (m : Once w) :
    (play g p (w.map retire)).words = (play g p w).words ∧
    (play g p (w.map retire)).relayHits = (play g p w).relayHits := by
  exact Agree.retired (fun _ _ _ _ => rfl) m

def Sounded (a : Pair) := a.left = true ∨ a.right = true

def Kept (w : List (Action ι)) := ∀ u ∈ w, u.keep = Duplex.full

theorem retire_vote :
    (∃ i ∈ g, p i = .live ∧ off (next g (retire u) p i)) ↔
      Sounded (vote g (retire u) p) := by
  constructor
  · rintro ⟨i,_,e,h⟩
    apply Classical.byContradiction
    intro z
    simp [Sounded] at z
    simp [next,update,e,z.1,z.2,off] at h
  rintro (v|v)
  all_goals have a := v
  all_goals simp only [vote,List.any_eq_true] at a
  all_goals obtain ⟨i,m,x⟩ := a
  all_goals refine ⟨i,m,?_⟩
  all_goals simp [offers,state,off,retire] at x
  all_goals have li : p i = .live := by grind
  all_goals simp [li] at x
  all_goals simp only [next,li,update,v]
  all_goals simp [retire,x,off] <;> split <;> simp

theorem Kept.rest (k : Kept (u::w)) : Kept w := by
  exact fun a h => k a (List.mem_cons_of_mem _ h)

theorem Kept.retire (k : Kept w) : Kept (w.map Return.retire) := by
  intro x h
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
  exact k a m

theorem Kept.off (k : Kept (u::w)) (e : Duplex.off (p i)) :
    Duplex.off (next g u p i) := by
  rw [next,k u List.mem_cons_self]
  cases m : p i <;> simp [m,Duplex.off] at e ⊢ <;> grind [update,Duplex.off,Duplex.full]

end Pinwheel.Collective.Flow.Return
