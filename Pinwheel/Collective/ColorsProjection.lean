import Pinwheel.Collective.ColorsHoles

/-! Restrict attention to the union of a triangle's offers. Items
outside it cannot be used to fill in missing positions in their union. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}
variable {p h : Nat}

def keep (s x : SetOf n) : SetOf n := fun i => s i && x i

def pad (s x : SetOf n) : SetOf n := fun i => !s i || x i

def project (s : SetOf n) (g : Flag n) : Flag n :=
  ⟨g.val ∘ keep s,fun x y => by
    have eq : keep s (unite x y) = unite (keep s x) (keep s y) := by
      funext t
      simp [keep,unite,Bool.and_or_distrib_left]
    simpa only [Function.comp_apply,eq] using g.property (keep s x) (keep s y)⟩

structure Complete (F : SetOf n → Bool) (i j l : SetOf n) : Prop where
  a : F i = false
  b : F j = false
  c : F l = false
  ab : F (unite i j) = true
  ac : F (unite i l) = true
  bc : F (unite j l) = true
  fullSet : unite i (unite j l) = full

theorem Premium.projected (pr : Premium k d F) (s : SetOf n) : Premium k d (F ∘ keep s) := by
  obtain ⟨w,b,ok⟩ := pr
  refine ⟨w.map (project s),b,fun x => ?_⟩
  have eq : read (w.map (project s)) x = read w (keep s x) := by
    simp [read,project,Function.comp_def]
  rw [eq]
  exact ok _

theorem restored (p : sub x s) : keep s (pad s x) = x := by
  funext t
  have := p t
  rw [Bool.eq_iff_iff]
  simp [keep,pad]; grind

theorem restoredPair (p : sub x s) (q : sub y s) :
    keep s (unite (pad s x) (pad s y)) = unite x y := by
  funext t
  have := p t
  have := q t
  rw [Bool.eq_iff_iff]
  simp [keep,pad,unite]; grind

theorem complete (t : Triangle F) (lo : F empty = false) (hd : 0 < d) (pr : Premium k d F) :
    ∃ G : SetOf n → Bool, Premium k d G ∧ G empty = false ∧ G full = true ∧
      ∃ i j l, Complete G i j l := by
  obtain ⟨i,j,l,a,b,c,ab,ac,bc⟩ := t
  let s := unite i (unite j l)
  have x : sub i s := Five.left _ _
  have y : sub j s := (Five.left _ _).trans (Five.right _ _)
  have z : sub l s := (Five.right _ _).trans (Five.right _ _)
  have bcs : sub (unite j l) s := Five.right _ _
  refine ⟨F ∘ keep s,pr.projected _,?_,?_,pad s i,pad s j,pad s l,?_⟩
  · have eq : keep s empty = empty := by funext p; simp [keep,empty]
    rw [Function.comp_apply,eq,lo]
  · have eq : keep s full = s := by funext p; simp [keep,full]
    simpa [eq] using pr.increasing hd _ _ bcs bc
  constructor <;> try simp only [Function.comp_apply,restored x,restored y,restored z,
    restoredPair x y,restoredPair x z,restoredPair y z,a,b,c,ab,ac,bc]
  funext p
  simp [s,pad,unite,full]; grind

end Pinwheel.Collective.Colors
