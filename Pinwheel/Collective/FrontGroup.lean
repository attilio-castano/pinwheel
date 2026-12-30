import Pinwheel.Collective.Front
import Pinwheel.Collective.CatalanStream

/-! Private requests truncate a common ordered reference. The wire takes the longer wait. -/
namespace Pinwheel.Collective.Front

open Synthesis

variable {k m h b i j l r z B : Int} {w f g : Map} {n t : Nat}

open Catalan (Columns)
open Booking (width joint)

variable {p : Paths} {q u : Nat} {table : Fin q → Map}

def Best (h : Int) (f : Map) (table : Fin q → Map) :=
  ∀ i, 0 ≤ i → i < h → (∃ u, table u i = f i) ∧ ∀ u, f i ≤ table u i

noncomputable def send (k h : Int) (p : Paths) (n : Nat) (table : Fin q → Map) : Columns q :=
  (List.range n).map (fun t u => bits (pulse k h p n (table u) t))

theorem Best.hold (a : Best h f table) (k p n t x) :
    Hold k h p n f t x ↔ ∃ u, Hold k h p n (table u) t x := by
  constructor
  · rintro ⟨i,lo,hi,hit,still,eq⟩
    obtain ⟨u,same⟩ := (a i lo hi).1
    refine ⟨u,i,lo,hi,hit,?_,eq⟩
    simpa only [wall,same] using still
  rintro ⟨u,i,lo,hi,hit,still,eq⟩
  have := (a i lo hi).2 u
  refine ⟨i,lo,hi,hit,?_,eq⟩
  unfold wall at *; omega

theorem bits.read (k h p n f t j) :
    Synthesis.bits (pulse k h p n f t) j = true ↔ ¬ Hold k h p n f t (2*j) := by
  simp only [Synthesis.bits,decide_eq_true_eq]
  unfold pulse
  split <;> simp_all <;> omega

theorem Best.sent (a : Best h f table) (k p n) :
    (send k h p n table).map joint = (word k h p n f).map bits := by
  unfold send word
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro t _
  funext j
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply,joint,decide_eq_true_eq,bits.read,a.hold,not_exists]

theorem send.private (p k h n) (j : Fin q) :
    (send k h p n table).map (fun row => row j) = (word k h p n (table j)).map bits := by
  simp [word,send,List.map_map,Function.comp_def]

theorem Lines.booking (a : Lines (width u) h n (even (width u)) p) (y : Target (width u) h n p f)
    (best : Best h f table) {x : Nat} (lo : 0 ≤ i) (hi : i < h)
    (start : (x : Int) = p 0 i+z*width u) :
    (Booking.best u ((send (width u) h p n table).map joint) x : Int) = f i+z*width u := by
  let ds := word (width u) h p n f
  have pos : 0 < width u := Int.natCast_pos.mp a.positive
  have encoded : (ds.map bits).map (issue u) = ds := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun d h => issue.bits pos (a.valid f d h))).trans (List.map_id _)
  rw [← issue.best,best.sent,encoded,start,(run.period (a.valid f)).translate,a.play y lo hi]

end Pinwheel.Collective.Front
