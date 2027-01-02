import Pinwheel.Collective.MeetingStack

/-! All non-public information fits one bit per bridge pair and step.
A public reference program restores direction, padding and rotations. -/
namespace Pinwheel.Collective.Meeting

open Crossing
open Classical

variable {m n t f j k i a b h l d r s : Nat}
variable {I : Type}
open Crossing.Layers

def Control.data (c : Control I) (i : I) := c.ab i ∨ c.ba i

def Control.restore (c : Control I) (u : I → Prop) : Control I :=
  ⟨c.a,c.b,fun i => c.ab i ∧ u i,fun i => c.ba i ∧ u i⟩

def Load (ref code : List (Control I)) :=
  List.zipWith Control.restore ref (code.map Control.data) = code

variable {l₁ l₂ r₁ r₂ : List (Control I)}

theorem Load.append (p : Load l₁ r₁) (q : Load l₂ r₂) (size : l₁.length = r₁.length) :
    Load (l₁++l₂) (r₁++r₂) := by
  unfold Load at *; rw [List.map_append,List.zipWith_append (by rwa [List.length_map]),p,q]

theorem Load.flip (p : Load l₁ r₁) :
    Load (l₁.map Control.flip) (r₁.map Control.flip) := by
  induction l₁ generalizing r₁
  · simp [Load] at p; subst r₁; rfl
  rename_i x l ih; cases r₁
  · rfl
  rename_i y r; simp only [Load,List.map_cons,List.zipWith_cons_cons,List.cons.injEq] at p ⊢
  refine ⟨?_,ih p.2⟩
  rw [show y.flip.data = y.data by funext i; simp [Control.data,Control.flip,or_comm]]
  exact congrArg Control.flip p.1

def allowAll : {n : Nat} → (g : Layers n) → g.Offer
  | _, .init _ => ()
  | _, .via g _ => (allowAll g, fun _ _ => True)

namespace Layout

def pattern (m n d : Nat) := allowAll (rings m n d)

variable {g : Layout m n I}

theorem schedule.load (g : Layout m n I) (f h d : Nat) (x : Table m n) :
    Load (g.schedule f h (fun _ _ => True) d) (g.schedule f h x d) := by
  induction d
  · rfl
  rename_i d ih; rw [schedule.succ,schedule.succ]
  refine ih.append ?_ (by rw [schedule.length,schedule.length])
  simp [Load,program,Control.restore,Control.data,emit]; rfl

theorem compile.load (g : Layout m n I) (h d : Nat) (x : (rings m n d).Offer) :
    Load (g.compile h d (pattern m n d)) (g.compile h d x) := by
  induction d
  · rfl
  rename_i d ih; rw [compile,compile]
  refine Load.append ?_ (Load.flip (schedule.load g.flip _ _ _ x.2)) ?_
  · exact (ih x.1.1).append (schedule.load g _ _ _ x.1.2) (by rw [compile.size,compile.size])
  simp only [List.length_append,compile.size,schedule.length]

abbrev Local := Fin 96 → Set 60
abbrev Lane := Index 15 16 60

def pack (x : Layers.test.Offer) : Local :=
  fun t i => ((code x)[t.val]'(by rw [(fast x x).1]; exact t.isLt)).data (⟨0,by decide⟩,i)

def unpack (u : Local) : List (Control Lane) :=
  let bits := List.ofFn fun j : Fin 96 => fun i : Lane => u j i.2
  List.zipWith Control.restore (code (pattern 15 16 12)) bits

theorem lane (i : Lane) : (⟨0,by decide⟩,i.2) = i := by
  refine Prod.ext ?_ rfl; apply Fin.ext
  have small : i.1.val < 1 := i.1.isLt; change 0 = i.1.val; omega

theorem unpack.eq (x : Layers.test.Offer) : unpack (pack x) = code x := by
  have data : List.ofFn (fun j : Fin 96 => fun i : Lane => pack x j i.2) = (code x).map Control.data := by
    apply List.ext_getElem (by rw [List.length_ofFn,List.length_map,(fast x x).1])
    intro t p q; rw [List.getElem_ofFn,List.getElem_map]; funext i; simp only [pack,lane]
  unfold unpack; rw [data]; exact compile.load board 4 12 x

theorem packed (x y : Layers.test.Offer) :
    answer (board.exec (start 15 16) (unpack (pack x)) (unpack (pack y))) ↔
      Layers.test.succeeds x y := by
  rw [unpack.eq,unpack.eq]; exact (fast x y).2.2

/-- Each owner's entire variable contribution, all side information
included, must span at least 5,760 bits if fixed before interaction. -/
theorem price.received (msg : Layers.test.Offer → Fin d → Set l)
    (decode : Layers.test.Offer → (Fin d → Set l) → Prop)
    (ok : ∀ x y, decode x (msg y) ↔ Layers.test.succeeds x y) : 5760 ≤ l*d := by
  obtain ⟨u,_,len,all⟩ := Whole.tables l d
  let tag := fun y => u.idxOf (msg y)
  have fit (y) : tag y < u.length := List.idxOf_lt_length_iff.mpr (all _)
  let f := fun (j : Nat) x => decide (decode x (u[j]?.getD (msg Layers.test.zero)))
  let t : Layers.test.Dialog := send false (l*d) tag f
  have good : Layers.test.Solves t := by
    intro y x; have bound := fit y; rw [len] at bound
    rw [show t = send false (l*d) tag f from rfl,send.read y x bound]
    have get : u[tag y]'(fit y) = msg y := List.getElem_idxOf (fit y)
    simp only [f,List.getElem?_eq_getElem (fit y),get,Option.getD,decide_eq_true_eq,ok]
  have lower := (Layers.cost false).2 t good (by simp)
  unfold t at lower; rw [send.length] at lower; exact lower

end Layout

end Pinwheel.Collective.Meeting
