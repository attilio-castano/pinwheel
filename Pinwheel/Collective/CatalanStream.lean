import Pinwheel.Collective.CatalanGroup
import Pinwheel.Collective.SynthesisBooking
import Pinwheel.Collective.BookingWire

/-! The physical Boolean alphabet, with one independent column per provider. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {f g w : Map} {k b i j r s z : Int} {n t : Nat}

open Booking (Day width best joint)

abbrev Columns (p : Nat) := List (Fin p → Day)

variable {p m x : Nat} {table : Fin p → Map}

noncomputable def Frame.send (a : Frame k b n w) (table : Fin p → Map) : Columns p :=
  (List.range n).map (fun t u => bits (a.letter (table u) t))

variable (a : Frame k b n w)

theorem Frame.sent (f t h) : bits (a.letter f t) h = true ↔ ¬a.Hold f t (2*h) := by
  simp only [bits,decide_eq_true_eq]
  unfold letter
  split <;> simp_all <;> omega

theorem Frame.joined (table : Fin p → Map) (t) :
    joint (fun u => bits (a.letter (table u) t)) = bits (a.letter (pool table) t) := by
  funext h
  rw [Bool.eq_iff_iff]
  simp only [joint,decide_eq_true_eq,a.sent,a.group,not_exists]

theorem Frame.length (table : Fin p → Map) : (a.send table).length = n := by
  simp [send]

theorem Frame.stream (table : Fin p → Map) :
    (a.send table).map joint = (a.word (pool table)).map bits := by
  unfold send word
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  exact fun t _ => a.joined table t

theorem Frame.real (c : Frame (width m) b n (even (width m))) (table : Fin p → Map) :
    ((c.send table).map joint).map (issue m) = c.word (pool table) := by
  rw [c.stream,List.map_map]
  have pos : 0 < width m := Int.natCast_pos.mp c.positive
  exact List.map_congr_left (g := id) (fun d h => issue.bits pos (c.valid _ d h)) |>.trans (List.map_id _)

/-- Observable action for any start in a window of h states.
Both origins are signed. A translated window can span the seam. -/
structure Effect (m : Nat) (h b c : Int) (f : Map) (ds : Columns p) : Prop where
  inside : ∀ i, 0 ≤ i → i < h → 0 ≤ f i ∧ f i < h
  play : ∀ (i : Int) (x : Nat) (z : Int), 0 ≤ i → i < h → (x : Int) = b+i+z*width m →
    (best m (ds.map joint) x : Int) = c+f i+z*width m

variable {c h v : Int} {ds es : Columns p}

theorem Effect.thenDo (first : Effect m h b c f ds) (second : Effect m h c v g es) :
    Effect m h b v (seq f g) (ds++es) := by
  constructor
  · intro y lo hi
    have bounds := first.inside y lo hi
    exact second.inside _ bounds.1 bounds.2
  intro y u q lo hi phase
  rw [List.map_append,Booking.append]
  have bounds := first.inside y lo hi
  exact second.play _ _ _ bounds.1 bounds.2 (first.play _ _ _ lo hi phase)

theorem Effect.skip (m : Nat) (p : Nat) (h b : Int) : Effect m h b b id ([] : Columns p) := by
  exact ⟨fun _ lo hi => ⟨lo,hi⟩, fun _ _ _ _ _ e => e⟩

theorem Frame.effect (layout : Frame (width m) b n (even (width m)))
    (ok : ∀ u, Rule (width m) (table u)) :
    Effect m (width m) b (b+n) (pool table) (layout.send table) := by
  have rule := pool.rule ok
  constructor
  · intro y lo hi; have := rule.valid y lo hi; omega
  intro y j q lo hi phase
  rw [← issue.best,layout.real,phase,(run.period (layout.valid _)).translate,layout.run rule lo hi]

theorem Effect.view {l : Int} (e : Effect m k b c f ds)
    (sub : ∀ i, 0 ≤ i → i < h → 0 ≤ l+i ∧ l+i < k)
    (range : ∀ i, 0 ≤ i → i < h → 0 ≤ f (l+i) ∧ f (l+i) < h) :
    Effect m h (b+l) c (fun i => f (l+i)) ds := by
  refine ⟨range,?_⟩
  intro y u q lo hi phase
  obtain ⟨low,high⟩ := sub y lo hi
  exact e.play _ u q low high (by omega)

theorem Frame.independent (u : Fin p) (f g : Fin p → Map) (same : f u = g u) :
    (a.send f).map (fun row => row u) = (a.send g).map (fun row => row u) := by
  simp [send,List.map_map,Function.comp_def,same]

end Pinwheel.Collective.Catalan
