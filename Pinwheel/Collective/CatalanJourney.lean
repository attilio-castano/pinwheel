import Pinwheel.Collective.CatalanArrival

/-! Joining frames preserves the optimum over all switches and optional waits. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {f g w : Map} {k b i j r s z : Int} {n t : Nat}

open Booking (width)

variable {h B c v : Int} {m p x : Nat}
  {rows : Fin p → Map} {trip : List (Fin p → Map)} {ds : Columns p}

/-- The last label can be an absorbing unreachable value.
Delaying departure, even when an offer exists, is permitted. -/
inductive Path (h : Int) : List (Fin p → Map) → Int → Int → Prop
  | done (i : Int) : Path h [] i i
  | leg {i j t : Int} {rows : Fin p → Map} {rest : List (Fin p → Map)}
      (u : Fin p) : i ≤ t → t < h → Path h rest (rows u t) j →
      Path h (rows::rest) i j

structure Solves (m : Nat) (h b c : Int) (trip : List (Fin p → Map)) (f : Map)
    (ds : Columns p) : Prop where
  effect : Effect m h b c f ds
  reached : ∀ i, 0 ≤ i → i < h → Path h trip i (f i)
  earliest : ∀ i j y, 0 ≤ i → i ≤ j → j < h → Path h trip j y → f i ≤ y

theorem Solves.empty (m p h b) : Solves m h b b ([] : List (Fin p → Map)) id [] := by
  refine ⟨Effect.skip _ _ _ _,fun _ _ _ => .done _,?_⟩
  intro i j y lo le hi path
  cases path
  exact le

theorem Leg.cons (leg : Leg h B rows) (size : B+h ≤ width m)
    (layout : Frame (width m) b n (even (width m)))
    (tail : Solves m h (b+n) c trip f ds) :
    Solves m h (b+B) c (rows::trip) (seq (earliest h B rows) f)
      (layout.send (liftRows h B rows) ++ ds) := by
  have first := leg.effect size layout
  refine ⟨first.thenDo tail.effect,?_,?_⟩
  · intro i lo hi
    obtain ⟨u,tie⟩ := (leg.best lo hi).1
    obtain ⟨a,z⟩ := first.inside i lo hi
    apply Path.leg (t := i) u (by omega) hi
    rw [tie]
    exact tail.reached _ a z
  intro i j y lo le hi path
  cases path
  rename_i t u time wait more
  have best := (leg.best lo (by omega : i < h)).2 u
  have fifo := (leg.offers u).fifo i t lo (by omega) time
  have inc := (leg.offers u).delay t (by omega) time
  exact tail.earliest _ _ y (first.inside _ lo (by omega : i < h)).1 (by omega) inc.2.2 more

/-- A word built by independently compiling the leg profiles. -/
inductive Route (m : Nat) (h B : Int) :
    Int → Int → List (Fin p → Map) → Columns p → Prop
  | empty (b : Int) : Route m h B b b [] []
  | cons {b c : Int} {n : Nat} {rows : Fin p → Map} {trip : List (Fin p → Map)}
      {tail : Columns p} (a : Leg h B rows)
      (layout : Frame (width m) b n (even (width m))) :
      Route m h B (b+n) c trip tail →
      Route m h B (b+B) c (rows::trip) (layout.send (liftRows h B rows) ++ tail)

theorem Route.solves (a : Route m h B b c trip ds) (size : B+h ≤ width m) :
    ∃ f, Solves m h b c trip f ds := by
  induction a
  · exact ⟨_,Solves.empty _ _ _ _⟩
  rename_i leg layout _ ih
  obtain ⟨g,tail⟩ := ih
  exact ⟨_,leg.cons size layout tail⟩

theorem Route.cost (a : Route m h B b c trip ds) :
    c = b+ds.length-(trip.length : Int)*B := by
  induction a
  · simp
  rename_i leg layout _ ih
  rw [List.length_append,layout.length,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
  omega

theorem Route.optimum (a : Route m h B b c trip ds) (size : B+h ≤ width m)
    (lo : 0 ≤ i) (hi : i < h) (phase : (x : Int) = b+i+z*width m) :
    let answer := (Booking.best m (ds.map Booking.joint) x : Int) - c - z*width m
    Path h trip i answer ∧ ∀ y, Path h trip i y → answer ≤ y := by
  obtain ⟨g,result⟩ := a.solves size
  have finish := result.effect.play i x z lo hi phase
  dsimp only
  rw [show (Booking.best m (ds.map Booking.joint) x : Int)-c-z*width m = g i by omega]
  exact ⟨result.reached _ lo hi,fun y => result.earliest i i y lo (by omega) hi⟩

/-- Complete frames of one full turn always suffice. The alignment
lemma also permits the two shorter origins used by the Python planner. -/
theorem Route.compile (wide : 2 ≤ m) (valid : ∀ leg ∈ trip, Leg h B leg) (b : Int) :
    ∃ c ds, Route m h B b c trip ds ∧ ds.length = trip.length*width m := by
  induction trip generalizing b
  · exact ⟨b,[],.empty _,by simp⟩
  rename_i rows trip ih
  have base : 2 ≤ (width m : Int) := by unfold width; omega
  have ready := allBases base (n := width m) (by omega) (b-B)
  obtain ⟨out,tail,plan,len⟩ := ih (fun l hl => valid l (List.mem_cons_of_mem _ hl)) (b-B+width m)
  have all := Route.cons (valid rows (by simp)) ready.frame plan
  rw [Int.sub_add_cancel] at all
  refine ⟨_,_,all,?_⟩
  rw [List.length_append,Frame.length,List.length_cons,Nat.succ_mul,len]
  omega

/-- For finite arrivals, report a local witness for a leg.
Ties give several witnesses. The last label means no connection. -/
theorem Leg.service (a : Leg h B rows) (lo : 0 ≤ i) (hi : i < h) :
    (∃ u, rows u i = earliest h B rows i ∧ rows u i < h-1) ↔ earliest h B rows i < h-1 := by
  obtain ⟨u,tie⟩ := (a.best lo hi).1
  constructor
  · rintro ⟨v,eq,t⟩; omega
  intro t; exact ⟨u,tie,by omega⟩

end Pinwheel.Collective.Catalan
