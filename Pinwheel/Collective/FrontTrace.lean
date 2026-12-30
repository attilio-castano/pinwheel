import Pinwheel.Collective.FrontIdentity
import Pinwheel.Collective.SynthesisPrune

/-! Recover separated lines from any realization of the identity on the active interval. -/
namespace Pinwheel.Collective.Front

open Synthesis

variable {k m h b i j l r z B : Int} {w f g : Map} {n t : Nat}

def trace (b : Int) (ds : List Map) (t : Nat) (i : Int) :=
  run (ds.take t) (b+i)

structure Idle (k h b B : Int) (n : Nat) (w : Map) (ds : List Map) : Prop where
  length : ds.length = n
  valid : ∀ d ∈ ds, Date k w d
  finish : ∀ i, 0 ≤ i → i < h → run ds (b+i) = b+n-B+i

variable {ds : List Map}

theorem trace.suffix (b ds t i) : run (List.drop t ds) (trace b ds t i) = run ds (b+i) := by
  unfold trace run
  rw [← List.foldl_append,List.take_append_drop]

theorem trace.next (b i) (time : t < ds.length) :
    trace b ds (t+1) i = ds[t] (trace b ds t i) := by
  unfold trace run
  rw [List.take_succ_eq_append_getElem time,List.foldl_append]
  rfl

theorem Idle.ordered (a : Idle k h b B n w ds) (size : h ≤ k)
    (t : Nat) (lo : 0 ≤ i) (lt : i < j) (hi : j < h) :
    trace b ds t i < trace b ds t j ∧ trace b ds t j < trace b ds t i+k := by
  have lift := run.lift (ds := ds.drop t) (fun d h => a.valid d (List.mem_of_mem_drop h))
  have left := a.finish i lo (by omega)
  have right := a.finish j (by omega) hi
  constructor
  · apply Int.lt_of_not_ge
    intro le
    have := lift.order _ _ le
    rw [trace.suffix,trace.suffix] at this
    omega
  apply Int.lt_of_not_ge
  intro le
  have := lift.order _ _ le
  rw [lift.turn,trace.suffix,trace.suffix] at this
  omega

theorem Idle.base (a : Idle k h b B n w ds) (cal : Waits k m w) (size : h ≤ k) :
    Base k h b B n w (trace b ds) := by
  refine ⟨⟨cal.positive,⟨m,cal.waits⟩,?_,?_,?_⟩,size,?_,?_⟩
  · exact fun t _ _ _ lo lt hi => a.ordered size t lo lt hi
  · intro t u i _ _
    have time : t < ds.length := by rwa [a.length]
    rw [trace.next _ _ time]
    exact (a.valid ds[t] (List.getElem_mem time)).move _
  · intro t u i _ _ held
    have time : t < ds.length := by rwa [a.length]
    rw [trace.next _ _ time] at held
    have force := (a.valid ds[t] (List.getElem_mem time)).force (trace b ds t i)
    have := cal.unit (trace b ds t i)
    by_cases same : w (trace b ds t i+1) = w (trace b ds t i)
    · have := force same; omega
    omega
  · intro i _ _; rfl
  intro i lo hi
  simpa [trace,List.take_of_length_le (Nat.le_of_eq a.length)] using a.finish i lo hi

theorem Family.idle (all : Family k h b B n w) (extra : 0 ≤ B) :
    ∃ ds, Idle k h b B n w ds := by
  have idOK : Catalan.Offer h B id := by
    constructor <;> intros <;> simp only [id_eq] <;> omega
  obtain ⟨ds,len,valid,finish⟩ := all id idOK
  exact ⟨ds,len,valid,finish⟩

theorem family_iff (cal : Waits k m w) (size : h ≤ k) (extra : 0 ≤ B) :
    Family k h b B n w ↔ ∃ ds, Idle k h b B n w ds := by
  refine ⟨fun all => all.idle extra,?_⟩
  rintro ⟨_,a⟩
  exact (a.base cal size).family

end Pinwheel.Collective.Front
