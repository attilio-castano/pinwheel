import Pinwheel.Collective.FiveProgram

/-! Correct one row at a time. The only condition on the table of
relative prices is a common E sum. C charges need no balancing. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback

variable {n : Nat} {x y : SetOf n} {c : Int} {w : Word n}
variable {f g : Op} {a b : Fee} {h j : SetOf n → Op} {p q : SetOf n → Fee}

variable {xs : List (SetOf n)}

def Stage (h : SetOf n → Op) (p : SetOf n → Fee) (c : Int) (xs : List (SetOf n)) :=
  ∃ j q, Reversible j ∧ Common q c ∧ Program j q ∧ ∀ y ∈ xs, j y = h y ∧ q y = p y

theorem stageStep (lib : Index.Complete 24) (maps : Reversible h) (fees : Common p c)
    (prior : ∀ y ∈ xs, More x y) (before : Stage h p c xs) :
    Stage h p c (x::xs) := by
  obtain ⟨j,q,rev,eq,prog,old⟩ := before
  obtain ⟨v,d,inj,move,bill,sum⟩ := correctAfter (rev x) (maps x) (q x) (p x)
  have zero : d.sum true = 0 := by rw [sum,fees x,eq x,Int.sub_self]
  have one : Offers id v 0 d := Choice.sufficient lib (by intro _ _; simp [zero])
  have both := prog.seq (choose one (gate x))
  refine ⟨_,_,?_,?_,both,?_⟩
  · intro y
    apply Function.Injective.comp _ (rev y)
    split
    · exact Function.injective_id
    exact inj
  · intro y
    rw [Fee.sum_add,through (rev y),eq y]
    split <;> simp [zero]
  rintro y mem
  rcases List.mem_cons.mp mem with rfl | tail
  · simp [gate,atRow,move,bill]
  obtain ⟨mh,bh⟩ := old _ tail
  simp only [gate,catches.mpr (prior y tail),if_true,Function.id_comp,mh,bh,true_and]
  ext
  simp

theorem sorted (lib : Index.Complete 24) (maps : Reversible h) (fees : Common p c)
    (ord : xs.Pairwise More) : Stage h p c xs := by
  induction xs
  · let u : SetOf n := fun _ => false
    exact ⟨_,_,fun _ => maps u,fun _ => fees u,flat lib (h u) (p u),by simp⟩
  rename_i x xs ih
  obtain ⟨later,rest⟩ := List.pairwise_cons.mp ord
  exact stageStep lib maps fees later (ih rest)

theorem programCommon (lib : Index.Complete 24) (maps : Reversible h)
    (fees : Common p c) : Program h p := by
  obtain ⟨j,q,_,_,result,eq⟩ := sorted lib maps fees (order n)
  have mh : j = h := funext fun x => (eq x (enumerate x)).1
  have ph : q = p := funext fun x => (eq x (enumerate x)).2
  rwa [← mh,← ph]

end Pinwheel.Collective.Five
