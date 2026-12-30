import Pinwheel.Collective.PlanarGroup

/-! Use the masked compiler in the same booking chains as the sparse timetable. -/
namespace Pinwheel.Collective.Planar

open Synthesis

variable {D : Grid} {p q r : Track} {G : Paths} {i j a b u v x y : Int} {t z : Nat}
variable {L : Layout} {M : Mask} {w : Word} {f : Map} {k : Int}
variable {c : Word}

open Booking (joint width)
open Front (Best Transfer)

variable {m n : Nat} {table : Fin n → Map}

theorem Legal.booking (size : L.k = width m) (enable : Checkpoints L M)
    (ok : Legal L M w) (work : Realizes L w f)
    {x : Nat} {z : Int} (lo : 0 ≤ i) (hi : i < L.h) (start : (x : Int) = L.P i+z*width m) :
    (Booking.best m ((moves L.k w L.n).map bits) x : Int) = L.Q (f i)+z*width m := by
  have pos := L.positive; rw [size] at pos
  have valid := ok.valid enable
  have encoded : ((moves L.k w L.n).map bits).map (issue m) = moves L.k w L.n := by
    rw [List.map_map]
    apply Eq.trans _ (List.map_id _)
    apply List.map_congr_left
    intro d mem
    have date := valid _ mem; rw [size] at date
    exact issue.bits (by omega) date
  rw [← issue.best,encoded,start,← size,(run.period valid).translate]
  exact congrArg (· + z * L.k) (work i lo hi)

theorem Least.transfer (g : Least D G) (small : Narrow D) (inside : Inside D M)
    (total : Total D M) (size : D.k = width m) (enable : Checkpoints D M)
    (p : ∀ i, Profile D (table i)) (a : Best D.h f table) :
    Transfer m D.h D.P D.Q f (send D M G table) := by
  have best := Profile.best p a
  constructor
  · intro i lo hi; have c := best.cell _ lo hi; have := c.top; have := c.le; omega
  intro i x z lo hi start
  rw [jointWord a]
  exact Legal.booking size enable (g.legal inside total f) (g.realizes small inside best) lo hi start

theorem Tested.transfer (h : Tested L M) (size : L.k = width m) (enable : Checkpoints L M) :
    ∃ c G, Library L M (emit (cut L M c) M G) ∧
    ∀ {n} (table : Fin n → Map) (f), (∀ i, Profile L (table i)) → Best L.h f table →
      Transfer m L.h L.P L.Q f (send (cut L M c) M G table) := by
  obtain ⟨c,base,runs⟩ := h.ready; obtain ⟨G,g⟩ := runs.least
  have inside := cut.inside L M c
  refine ⟨c,G,fun a p => ⟨g.legal inside base.valid.total a,g.realizes base.narrow inside p⟩,?_⟩
  intro n table f p best
  exact g.transfer base.narrow inside base.valid.total size enable p best

end Pinwheel.Collective.Planar
