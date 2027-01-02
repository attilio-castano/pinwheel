import Pinwheel.Collective.ChoiceChange

/-! Exact order law for both operations and both state-dependent
bills, up to a common base on each guard. Use the witness package
for the two finite certificates. -/
namespace Pinwheel.Collective.Feedback.Choice

open Rate Index Weight

def Ordered := ∀ {u v : Word}, Below u v →
  (action u wide).Perm wide → (action v wide).Perm wide →
    total true wide v ≤ total true wide u

def Allowed (f g : Op) (x y : Fee) :=
  Function.Injective f → Function.Injective g → y.sum true ≤ x.sum true

variable {f g : Op} {x y : Fee} {w : Word} {b : Bool → Int}

theorem arrival (p : Pays w f x b) (q : Digit) :
    arrive w q.val = (f q).val := by
  have lt : q.val < 36 := by omega
  obtain ⟨small,eq⟩ := advance w lt
  rw [represented, (p q).1] at eq
  exact Index.unique ⟨_,small⟩ (f q) eq

theorem perm (p : Pays w f x b) (distinct : Function.Injective f) :
    (action w wide).Perm wide := by
  have images : action w wide = (List.finRange 5).map fun i => (f i).val := by
    rw [action, show wide = (List.finRange 5).map Fin.val from rfl, List.map_map]
    exact List.map_congr_left fun i _ => arrival p i
  rw [images]
  let ys := (List.finRange 5).map fun i => (f i).val
  have live : ys.Nodup := List.Pairwise.map _
    (fun a b ne eq => ne (distinct (Fin.ext eq))) (List.nodup_finRange 5)
  have sub : ys ⊆ wide := by
    intro q h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (f i).isLt
  apply (List.perm_ext_iff_of_nodup live (by decide : wide.Nodup)).mpr
  intro q
  refine ⟨fun h => sub h, fun mem => ?_⟩
  apply Classical.byContradiction
  intro missing
  have extra : (q::ys).Nodup := List.nodup_cons.mpr ⟨missing,live⟩
  have more : q::ys ⊆ wide := by
    intro n hn
    rcases List.mem_cons.mp hn with rfl | rest
    · exact mem
    exact sub rest
  have imposs := extra.length_le_of_subset more
  simp [ys,wide] at imposs

theorem total_price (p : Pays w f x b) (s : Bool) :
    (total s wide w : Int) = 5*b s + x.sum s := by
  have value (q : Digit) : (bill s q.val w : Int) = b s + x s q := by
    have lt : q.val < 36 := by omega
    rw [counted lt, represented, (p q).2]
  change ((bill s 0 w + (bill s 1 w + (bill s 2 w + (bill s 3 w + (bill s 4 w + 0)))) : Nat) : Int) = _
  simp only [Int.natCast_add, Int.natCast_zero, Fee.sum]
  rw [show (bill s 0 w : Int) = b s + x s 0 from value 0,
    show (bill s 1 w : Int) = b s + x s 1 from value 1,
    show (bill s 2 w : Int) = b s + x s 2 from value 2,
    show (bill s 3 w : Int) = b s + x s 3 from value 3,
    show (bill s 4 w : Int) = b s + x s 4 from value 4]
  omega

theorem necessary (order : Ordered) (p : Offers f g x y) : Allowed f g x y := by
  intro a c
  obtain ⟨l,h,b,below,low,high⟩ := p
  have bound := order below (perm low a) (perm high c)
  have first := total_price low true
  have second := total_price high true
  omega

theorem characterization (complete : Index.Complete 24) (order : Ordered) :
    Offers f g x y ↔ Allowed f g x y := by
  exact ⟨necessary order, sufficient complete⟩

end Pinwheel.Collective.Feedback.Choice
