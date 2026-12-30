import Pinwheel.Collective.MeetingPayload

/-! Stagger the rings by half a symbol. Every new B arrival can be read
on the return trip before either rotation arrives. -/
namespace Pinwheel.Collective.Fold

open Meeting Crossing
open Crossing.Layers

variable {m n t f j k i a b h l d r s : Nat} {I : Type}
    {g : Layout m n I} {c : Control I}

def early (g : Layout m n I) (x : Rail m n) (c : Control I) (v : Fin n) :=
  x.b v ∨ ∃ i, g.b i = v ∧ c.ab i ∧ x.a (g.a i)

def phased (g : Layout m n I) (x : Rail m n) (c : Control I) : Rail m n :=
  ⟨fun u => (c.a ∧ x.a (addr 1 u)) ∨ ∃ i, g.a i = addr 1 u ∧ c.ba i ∧ early g x c (g.b i),
   fun v => c.b ∧ early g x c (addr 1 v)⟩

/-- No lost forward write and no new two-hop path, except a copy
which the A rotation is already carrying. -/
def Safe (g : Layout m n I) (c : Control I) :=
  (∀ i, c.ab i → c.b) ∧
  ∀ i k, c.ab i → c.ba k → g.b i = g.b k → c.a ∧ g.a i = g.a k

theorem Safe.correct (ok : Safe g c) (x : Rail m n) :
    phased g x c = g.step x c := by
  unfold phased Layout.step; congr 1
  · funext u; apply propext; constructor
    · rintro (old|⟨k,pos,hit,old|⟨i,there,yes,new⟩⟩)
      · exact Or.inl old
      · exact Or.inr ⟨k,pos,hit,old⟩
      obtain ⟨keep,same⟩ := ok.2 i k yes hit there
      exact Or.inl ⟨keep,by rwa [same,pos] at new⟩
    rintro (old|⟨k,pos,hit,x⟩)
    · exact Or.inl old
    exact Or.inr ⟨k,pos,hit,Or.inl x⟩
  funext v; apply propext; constructor
  · rintro ⟨keep,old|new⟩
    · exact Or.inl ⟨keep,old⟩
    exact Or.inr new
  rintro (⟨keep,old⟩|⟨i,p,q,a⟩)
  · exact ⟨keep,Or.inl old⟩
  exact ⟨ok.1 i q,Or.inr ⟨i,p,q,a⟩⟩

theorem exactCondition : (∀ x, phased g x c = g.step x c) ↔ Safe g c := by
  refine ⟨?_,Safe.correct⟩
  intro equal; constructor
  · intro i forward
    let x : Rail m n := ⟨fun _ => True,fun _ => False⟩
    have on : (g.step x c).b (back (g.b i)) := Or.inr ⟨i,(Layout.forward _).symm,forward,trivial⟩
    rw [← equal] at on; exact on.1
  intro i k forward reverse joined
  let x : Rail m n := ⟨fun u => g.a i = u,fun _ => False⟩
  have on : (phased g x c).a (back (g.a k)) :=
    Or.inr ⟨k,(Layout.forward _).symm,reverse,Or.inr ⟨i,joined,forward,rfl⟩⟩
  rw [equal] at on; simp [Layout.step,x,Layout.forward] at on; exact on

end Pinwheel.Collective.Fold
