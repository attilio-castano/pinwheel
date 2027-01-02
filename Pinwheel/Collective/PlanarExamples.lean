import Pinwheel.Collective.PlanarPrice

/-! Compile from demonstrations without changing any unanimous decision. -/
namespace Pinwheel.Collective.Planar

open Synthesis

variable {D : Grid} {p q r : Track} {G : Paths} {i j a b u v x y : Int} {t z : Nat}
variable {L : Layout} {M : Mask} {w : Word} {f : Map} {k : Int}
variable {c : Word}

def Seen {α : Type} (words : α → Word) : Mask :=
  fun t x b => ∃ a, words a t x = b

def Examples {α : Type} (L : Layout) (words : α → Word) :=
  ∀ d, 0 ≤ d → ∃ a, Realizes L (words a) (capShift L d)

def Library (L : Layout) (M : Mask) (code : Map → Word) :=
  ∀ f, Profile L f → Legal L M (code f) ∧ Realizes L (code f) f

variable {α : Type} {words : α → Word}

theorem Examples.tested (h : Examples L words) : Tested L (Seen words) := by
  intro d lo; obtain ⟨v,r⟩ := h d lo
  exact ⟨words v,fun _ _ _ => ⟨v,rfl⟩,r⟩

theorem Seen.preserve (old : ∀ a, Legal L M (words a)) (new : Legal L (Seen words) w) :
    Legal L M w := by
  intro t time x
  obtain ⟨a,eq⟩ := new _ time x
  rw [← eq]; exact old a _ time x

theorem Examples.compile (h : Examples L words) :
    ∃ c G, Reference L (Seen words) c ∧ Least (cut L (Seen words) c) G ∧
      Library L (Seen words) (emit (cut L (Seen words) c) (Seen words) G) := by
  obtain ⟨c,base,runs⟩ := h.tested.ready
  obtain ⟨G,g⟩ := runs.least
  have inside := cut.inside L (Seen words) c
  exact ⟨c,G,base,g,fun f p => ⟨g.legal inside base.valid.total f,g.realizes base.narrow inside p⟩⟩

theorem Examples.lower (h : Examples L words) :
    ∃ f : Threshold L → Free L (Seen words), Function.Injective f := by
  exact h.tested.lower

theorem Library.examples {code} (h : Library L M code) :
    Examples L (fun p : {f // Profile L f} => code p.val) := by
  exact fun d lo => ⟨⟨_,L.shift (d := d) lo⟩,(h _ (L.shift lo)).2⟩

theorem Library.lower {code} (h : Library L M code) :
    ∃ f : Threshold L → Nat × Int, Function.Injective f ∧
      ∀ p, (f p).1 < L.n ∧ 0 ≤ (f p).2 ∧ (f p).2 < L.k ∧
        Varies L code (f p).1 (f p).2 := by
  obtain ⟨f,inj⟩ := h.examples.lower
  refine ⟨fun p => (f p).val,fun _ _ eq => inj (Subtype.ext eq),?_⟩
  intro p
  obtain ⟨time,lo,hi,⟨a,l⟩,⟨b,r⟩⟩ := (f p).property
  refine ⟨time,lo,hi,a.val,b.val,a.property,b.property,?_⟩
  intro eq
  have impossible : false = true := l.symm.trans (eq.trans r)
  contradiction

end Pinwheel.Collective.Planar
