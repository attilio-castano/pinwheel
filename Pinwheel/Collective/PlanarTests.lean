import Pinwheel.Collective.PlanarFrame

/-! Capped uniform shifts witness every independent diagonal test. -/
namespace Pinwheel.Collective.Planar

open Synthesis

variable {D : Grid} {p q r : Track} {G : Paths} {i j a b u v x y : Int} {t z : Nat}
variable {L : Layout} {M : Mask} {w : Word} {f : Map} {k : Int}
variable {c : Word}

def Tested (L : Layout) (M : Mask) :=
  ∀ d, 0 ≤ d → ∃ w, Legal L M w ∧ Realizes L w (capShift L d)

def Ready (L : Layout) (M : Mask) :=
  ∃ c, Reference L M c ∧ Runs (cut L M c)

theorem Feasible.tested (h : Feasible L M) : Tested L M := by
  exact fun d pos => h _ (L.shift pos)

theorem Tested.reference (h : Tested L M) : ∃ c, Reference L M c := by
  obtain ⟨w,l,r⟩ := h 0 (Int.le_refl _)
  refine ⟨w,l,?_⟩
  intro i lo hi
  have eq := (L.neutral.cell i lo hi).shifted (d := 0) (by simp)
  rw [← eq]; exact r _ lo hi

theorem Tested.runs (h : Tested L M) (base : Reference L M c) : Runs (cut L M c) := by
  intro d pos
  obtain ⟨w,l,r⟩ := h d pos
  refine ⟨fun i => clip L c i (i+d) (ref L w i),?_,?_⟩
  · intro i j e disp
    rw [show i+d = j by omega]
    exact base.clipped e (l.path r e.lo e.hi (e.shifted disp))
  intro i j e prev disp
  rw [show i-1+d = j-1 by omega,show i+d = j by omega]
  apply base.separate prev e (by omega) (by omega)
  intro t time
  apply r.order prev.lo prev.hi e.lo e.hi _ time
  change Cell L i j at e; change Cell L (i-1) (j-1) at prev
  rw [prev.shifted (d := d) (by omega),e.shifted disp]; omega

theorem Tested.ready (h : Tested L M) : Ready L M := by
  obtain ⟨c,base⟩ := h.reference
  exact ⟨c,base,h.runs base⟩

theorem tested_iff {B : Int} (limit : ∀ i, 0 ≤ i → i < L.h → L.H i ≤ i+B) :
    Tested L M ↔ ∀ d, 0 ≤ d → d ≤ B → ∃ w, Legal L M w ∧ Realizes L w (capShift L d) := by
  constructor
  · exact fun h d lo _ => h d lo
  intro h d lo
  by_cases hi : d ≤ B
  · exact h d lo hi
  have pos : 0 ≤ B := by
    have := limit 0 (by omega) L.src.labels
    have := (L.cap.delay 0 (by omega) L.src.labels).1
    omega
  obtain ⟨w,l,r⟩ := h B pos (Int.le_refl _)
  refine ⟨w,l,?_⟩
  intro i low top; rw [r _ low top]
  have := limit _ low top; unfold capShift; congr 1; omega

end Pinwheel.Collective.Planar
