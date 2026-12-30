import Pinwheel.Collective.ChoiceLaw
import Pinwheel.Collective.RateInterior

/-! Make duration and both base prices common to a finite instruction
set. Padding works after *either* action, even if its state has moved. -/
namespace Pinwheel.Collective.Feedback.Choice

open Index Rate Weight

structure OpCode where
  low : Op
  high : Op
  left : Fee
  right : Fee

def OpCode.legal (o : OpCode) := Allowed o.low o.high o.left o.right

def margin (m n c e : Nat) :=
  3*e+m ≤ n ∧ n+11*e+m ≤ 8*c ∧ c+m ≤ 2*e

def money (c e : Nat) (s : Bool) : Int := channel s c e

def Exact (o : OpCode) (n c e : Nat) (l h : Word) :=
  l.length = n ∧ Below l h ∧
  Pays l o.low o.left (money c e) ∧ Pays h o.high o.right (money c e)

def HasCode (o : OpCode) (n c e : Nat) : Prop := ∃ l h, Exact o n c e l h

variable {k n c e : Nat} {f : Op} {x : Fee} {b : Bool → Int} {w v : Word}

theorem pay_tail {j u : Nat} (pay : Pays w f x b) (pad : Filled v k j u)
    (left : b false + j = (c : Int)) (right : b true + u = (e : Int)) :
    Pays (w++v) f x (money c e) := by
  intro q
  rw [Feedback.append, (pay q).1]
  refine ⟨(pad.2 (f q)).1, fun s => ?_⟩
  rw [charge_append, (pay q).1, (pad.2 (f q)).2, Int.natCast_add, (pay q).2]
  cases s <;> simp [money,channel] <;> omega

theorem spacious (o : OpCode) (code : Offers o.low o.high o.left o.right) :
    ∃ m, ∀ n c e, margin m n c e → HasCode o n c e := by
  obtain ⟨l,h,b,ordered,lo,hi⟩ := code
  refine ⟨30+l.length+20*((b false).natAbs+(b true).natAbs),?_⟩
  intro n c e room
  unfold margin at room
  let k := n-l.length
  let j := ((c : Int) - b false).toNat
  let u := ((e : Int) - b true).toNat
  have pad : Filled (realize k j u) k j u := by
    apply saturated <;> dsimp [k,j,u] <;> omega
  have left : b false + j = (c : Int) := by unfold j; omega
  have right : b true + u = (e : Int) := by unfold u; omega
  refine ⟨_,_,?_, ordered.seq (Below.same _), pay_tail lo pad left right, pay_tail hi pad left right⟩
  rw [List.length_append, pad.1]
  omega

theorem alphabet (complete : Index.Complete 24) (ops : List OpCode)
    (legal : ∀ a ∈ ops, a.legal) : ∃ m, ∀ n c e, margin m n c e → ∀ a ∈ ops, HasCode a n c e := by
  induction ops
  · exact ⟨0,by simp⟩
  rename_i a ops ih
  obtain ⟨k,head⟩ := spacious a (sufficient complete (legal a (.head _)))
  obtain ⟨j,tail⟩ := ih fun x hx => legal x (.tail a hx)
  refine ⟨max k j,?_⟩
  intro n c e room o h
  rcases List.mem_cons.mp h with rfl | mem
  · exact head n c e (by unfold margin at room ⊢; omega)
  exact tail n c e (by unfold margin at room ⊢; omega) o mem

theorem uniform (complete : Index.Complete 24) (order : Ordered) (ops : List OpCode) :
    (∃ n c e, ∀ a ∈ ops, HasCode a n c e) ↔ ∀ a ∈ ops, a.legal := by
  constructor
  · rintro ⟨n,c,e,all⟩ a mem
    obtain ⟨l,h,_,ord,lo,hi⟩ := all a mem
    exact necessary order ⟨l,h,_,ord,lo,hi⟩
  intro legal
  obtain ⟨m,all⟩ := alphabet complete ops legal
  exact ⟨16*m,9*m,5*m,all _ _ _ (by unfold margin; omega)⟩

end Pinwheel.Collective.Feedback.Choice
