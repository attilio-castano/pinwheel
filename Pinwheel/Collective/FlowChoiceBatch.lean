import Pinwheel.Collective.FlowChoiceCost

/-! Attain the one-batch price by polling demand in each preferred subtree.
Every answer is computed locally from the public ORs and one input bit. -/
namespace Pinwheel.Collective.Flow.Choice

open Screen
variable {α β γ : Type} {a : Bool} {x x' : Mask α} {y y' : Mask β}
  {P : Rule α} {Q : Rule β} {m n : Nat} {extra : Bool}

def poll {α : Type} : Offers α (Mask α) := fun i b m => b && m i

def extend (a : Bool) (ps : List (Mask α)) :=
  if a then everybody::ps else ps

def queries (a : Bool) (ps : List (Mask α)) (qs : List (Mask β)) :=
  (extend a ps).map (fun v => Sum.elim v nobody) ++
  qs.map (fun v => Sum.elim nobody v)

structure Exact (P : Rule α) (ps : List (Mask α)) : Prop where
  price : Price P ps.length
  send : Tells P false poll ps

variable {ps : List (Mask α)} {qs : List (Mask β)} {c : Mask α} {d : Mask β}

theorem start (g : List α) (h : Covers g) (z : g ≠ []) : Exact (block g h z) [] := by
  refine ⟨zero _,?_⟩
  intro x y _
  exact ⟨fun _ t => t,by simp⟩

theorem ext_size : (extend a ps).length = ps.length + a.toNat := by
  cases a <;> rfl

theorem total : (queries a ps qs).length = ps.length + qs.length + a.toNat := by
  simp only [queries,List.length_append,List.length_map,ext_size]
  omega

theorem all_bits : bus P poll x everybody = P.jobs.any x := by
  simp [bus,poll,everybody]

theorem no_bits : bus P poll x nobody = false := by
  simp [bus,poll,nobody]

theorem Exact.add (h : Exact P ps) (a : Bool) : Tells P a poll (extend a ps) := by
  cases a
  · exact h.send
  intro x y t
  have k : Local P false x y := h.send fun j m => t j (List.mem_cons_of_mem _ m)
  refine ⟨k.1,fun _ => ?_⟩
  rw [←all_bits,←all_bits]
  exact t _ List.mem_cons_self

theorem poll_left :
    bus (join a P Q) poll (Sum.elim x y) (Sum.elim c nobody) = bus P poll x c := by
  rw [wire]
  change (bus P poll x c || bus Q poll y nobody) = _
  simp [no_bits]

theorem poll_right :
    bus (join a P Q) poll (Sum.elim x y) (Sum.elim nobody d) = bus Q poll y d := by
  rw [wire]
  change (bus P poll x nobody || bus Q poll y d) = _
  simp [no_bits]

theorem Exact.pair (r : Exact P ps) (s : Exact Q qs) (a : Bool) :
    Exact (join a P Q) (queries a ps qs) := by
  constructor
  · rw [total]; exact r.price.add s.price a
  intro x y
  rw [←split x,←split y]
  intro t
  apply Local.together
  · apply r.add a
    intro c h
    have m : Sum.elim c nobody ∈ queries a ps qs :=
      List.mem_append_left _ (List.mem_map.mpr ⟨c,h,rfl⟩)
    simpa only [poll_left] using t _ m
  apply s.send
  intro d h
  have m : Sum.elim nobody d ∈ queries a ps qs :=
    List.mem_append_right _ (List.mem_map.mpr ⟨d,h,rfl⟩)
  simpa only [poll_right] using t _ m

theorem Exact.minimum {p : Offers α γ} {l : List γ} (h : Exact P ps) (t : Tells P extra p l) :
    (extend extra ps).length ≤ l.length := by
  rw [ext_size]
  exact h.price.bound t

end Pinwheel.Collective.Flow.Choice
