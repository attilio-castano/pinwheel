import Pinwheel.Collective.PlanarExamples

/-! Independent providers implement pointwise minimum in one shared word. -/
namespace Pinwheel.Collective.Planar

open Synthesis

variable {D : Grid} {p q r : Track} {G : Paths} {i j a b u v x y : Int} {t z : Nat}
variable {L : Layout} {M : Mask} {w : Word} {f : Map} {k : Int}
variable {c : Word}

open Booking (joint width)
open Front (Best Transfer)

variable {m n : Nat} {table : Fin n → Map}

def Checkpoints (L : Layout) (M : Mask) :=
  ∀ t, t < L.n → ∀ x, M t (x%L.k) false → x%L.k%2 = 0

noncomputable def send (D : Grid) (M : Mask) (G : Paths) (table : Fin n → Map) :
    Catalan.Columns n :=
  (List.range D.n).map (fun t i => bits (pulse D.k (emit D M G (table i)) t))

theorem Legal.valid (h : Legal L M w) (enable : Checkpoints L M) :
    ∀ d ∈ moves L.k w L.n, Date L.k (even L.k) d := by
  intro d mem; obtain ⟨t,early,rfl⟩ := List.mem_map.mp mem
  refine ⟨pulse.move _ _ _,?_,pulse.turn _ _ _⟩
  intro x held; rw [even.next] at held
  unfold pulse; split
  · rfl
  rename_i wait
  have e := h t (List.mem_range.mp early) x
  rw [(Bool.not_eq_true _).mp wait] at e
  unfold permit at held; rw [if_pos (enable _ (List.mem_range.mp early) _ e)] at held; omega

theorem Profile.best (p : ∀ i, Profile L (table i)) (a : Best L.h f table) :
    Profile L f := by
  constructor
  · intro i lo hi; obtain ⟨v,eq⟩ := (a i lo hi).1
    rw [← eq]; exact (p v).cell _ lo hi
  intro i j lo le hi; obtain ⟨v,eq⟩ := (a j (by omega) hi).1
  rw [← eq]; exact Int.le_trans ((a i lo (by omega)).2 v) ((p v).fifo i j lo le hi)

theorem common (a : Best D.h f table) (M G t x) :
    emit D M G f t x = true ↔ ∀ v, emit D M G (table v) t x = true := by
  simp only [emit.read]
  constructor
  · rintro ⟨yes,ok⟩ v; refine ⟨yes,?_⟩
    intro i j hit
    obtain ⟨y,eq,s⟩ := hit
    exact Int.le_trans (ok _ _ ⟨y,eq,s⟩) ((a _ s.go.cell.lo s.go.cell.hi).2 v)
  intro h
  obtain ⟨v,_⟩ := (a 0 (by omega) D.src.labels).1
  refine ⟨(h v).1,?_⟩
  rintro i j ⟨y,eq,s⟩
  obtain ⟨u,hit⟩ := (a _ s.go.cell.lo s.go.cell.hi).1
  rw [← hit]; exact (h u).2 _ _ ⟨y,eq,s⟩

theorem read (k w t x) : bits (pulse k w t) x = true ↔ w t (2*x%k) = true := by
  unfold bits pulse; rw [decide_eq_true_eq]; split <;> simp_all <;> omega

theorem jointWord (a : Best D.h f table) (M G) :
    (send D M G table).map joint = (moves D.k (emit D M G f) D.n).map bits := by
  unfold send moves; rw [List.map_map,List.map_map]
  apply List.map_congr_left; intro t _; funext x
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply,joint,decide_eq_true_eq,read,common a]

theorem privateWord (D M G) (i : Fin n) :
    (send D M G table).map (fun row => row i) =
      (moves D.k (emit D M G (table i)) D.n).map bits := by
  simp [send,moves,List.map_map,Function.comp_def]

end Pinwheel.Collective.Planar
