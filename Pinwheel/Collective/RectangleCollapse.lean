import Pinwheel.Collective.RectangleFit

/-! One unrestricted rectangle per source predicate suffices to simulate one whole group. -/
namespace Pinwheel.Collective.Rectangle

open Layers (cube member unique)
variable {n m k p : Nat} {x y z : Label} {ls : List (List Box)} {l : List Box}
variable {g : List Label} {r : Box} {i j : Nat}
open Listen (bits)
open Checkpoint (Test row)
variable {fs : List (Label → Bool)} {f h : Label → Bool} {vs : List Test} {v : Test}

def Supported (n : Nat) (fs : List (Label → Bool)) (l : List Box) :=
  ∀ r ∈ l, ∀ y : Label, y.length = n → r.b y = true → Spans n fs r.a

def collapse (n : Nat) (fs : List (Label → Bool)) (l : List Box) :=
  fs.map fun p => Box.mk p fun y => l.any (fun r => allows n p r.a && r.b y)

def Wired (n : Nat) (fs : List (Label → Bool)) (l : List Box) :=
  ∀ r ∈ l, Eligible n fs r.a

def source (fs : List (Label → Bool)) := (fun _ : Label => true) :: fs.dropLast

theorem compressed (s : Supported n fs l) (a : x.length = n) (b : y.length = n) :
    active (collapse n fs l) x y = active l x y := by
  apply Bool.eq_iff_iff.mpr
  simp only [active,collapse,List.any_map,List.any_eq_true,Box.holds,Function.comp_apply,
    Bool.and_eq_true]
  constructor
  · rintro ⟨p,_,t,r,v,e,u⟩
    exact ⟨r,v,allowed.mp e x a t,u⟩
  rintro ⟨r,v,w,u⟩
  obtain ⟨p,d,t,e⟩ := s r v y b u x a w
  exact ⟨p,d,t,r,v,allowed.mpr e,u⟩

theorem Wired.withUnit (s : Wired n fs l) : Supported n (source fs) l := by
  intro r v _ _ _ x a w
  rcases (s r v).union with t|t
  · exact ⟨_,List.mem_cons_self,rfl,fun y b _ => t y b⟩
  obtain ⟨p,g,d,h⟩ := t x a w
  exact ⟨p,List.mem_cons_of_mem _ g,d,h⟩

theorem readSmall (s : ∀ l ∈ ls, Wired n fs l) (a : x.length = n) (b : y.length = n) :
    read (ls.map (collapse n (source fs))) x y = read ls x y := by
  induction ls
  · rfl
  rename_i l ls ih
  rw [List.map_cons,read,read,compressed (s l List.mem_cons_self).withUnit a b]
  rw [ih fun g v => s g (List.mem_cons_of_mem _ v)]

end Pinwheel.Collective.Rectangle
