import Pinwheel.Collective.SwitchStagger
import Pinwheel.Collective.SwitchVoters

/-! Conditional programs with any feasible common miss vector and the fewest necessary edits. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {qs : List (Option Nat)} {δ g : Nat → Nat}
  {p : Script}

def mirror (w : List Frame) : Script := w.map fun d => (d,d)

def debt (g δ : Nat → Nat) (i : Nat) := δ i - fee i (g i)

def Prices (K : Nat) (p : Script) (xs : List Nat) (g δ : Nat → Nat) :=
  ∀ i ∈ xs, Maps K (left p) i i (δ i) ∧ Maps K (right p) i (g i) (δ i)

theorem mirror_cost (K : Nat) (w : List Frame) : Budget K (mirror w) 0 := by
  induction w
  · exact emptyBudget K
  · rename_i c w ih
    exact (Budget.same K c).seq ih

theorem Prices.run (h : Prices K p xs g δ) (safe : Passive p) (votes : List Bool)
    (hi : i ∈ xs) : Maps K (choose votes p) i (if votes.any id then g i else i) (δ i) := by
  rw [chosen safe]
  split
  · exact (h i hi).2
  · exact (h i hi).1

theorem Prices.fees (h : Prices K p xs g δ) : ∀ i ∈ xs, fee i (g i) ≤ δ i := by
  exact fun i hi => (h i hi).2.lower

theorem fill_debt (h : Dues K 0 xs (debt g δ) w) (act : ∀ i ∈ xs, Choice K p i (g i))
    (able : ∀ i ∈ xs, fee i (g i) ≤ δ i) : Prices K (mirror w ++ p) xs g δ := by
  intro i hi
  have paid : debt g δ i + fee i (g i) = δ i := Nat.sub_add_cancel (able i hi)
  have a := (h.bill i hi).seq (act i hi).1
  have b := (h.bill i hi).seq (act i hi).2
  rw [paid] at a b
  simpa [left,right,mirror,List.map_map,Function.comp_def] using And.intro a b

theorem prices_iff (prob : Problem K xs g) (pos : 0 < K)
    (ord : (0 :: xs).Pairwise (· < ·)) :
    (∃ p : Script, Passive p ∧ Prices K p xs g δ ∧ edits K p = (support xs g).length ∧
      p.length ≤ (xs.map (debt g δ)).sum + 1 + 2*(support xs g).length) ↔
      ∀ i ∈ xs, fee i (g i) ≤ δ i := by
  constructor
  · rintro ⟨_,_,h,_,_⟩; exact h.fees
  intro can
  have index : ∀ i ∈ 0 :: xs, i < K := by simpa [pos] using prob.index
  obtain ⟨p,hp,ep,len,act,_⟩ := optimal prob (List.pairwise_cons.mp ord).1
  have due := staggered (debt g δ) ord index
  have run := fill_debt due act can
  have safe := (mirror_cost K (stagger (debt g δ) 0 xs)).seq (show Budget K p (support xs g).length from ⟨hp,Nat.le_of_eq ep⟩)
  refine ⟨_,safe.safe,run,?_,?_⟩
  · have lo := lower (g:=g) prob.clean prob.index (fun i hi => ⟨_,_,run i hi⟩)
    exact Nat.le_antisymm (by simpa using safe.limit) lo
  · rw [List.length_append,mirror,List.length_map,due.size]
    omega

end Pinwheel.Collective.Switch
