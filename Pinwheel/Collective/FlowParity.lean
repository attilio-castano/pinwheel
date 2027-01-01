import Pinwheel.Collective.FlowRestriction

/-! Parity needs one shared OR per input, even with feedback. A vector
of private results faces the same bound whenever changing each input
also changes a different owner's result. -/
namespace Pinwheel.Collective.Flow.Question

variable {I Y : Type} [DecidableEq I] {g l : List I} {n : Nat}

def flip (i : I) (x : I → Bool) := fun j => if i = j then !x j else x j

def parity : List I → (I → Bool) → Bool
  | [], _ => false
  | i::l, x => x i ^^ parity l x

variable {i : I} {x : I → Bool}

theorem agree (e : i ∉ l) : Match l x (flip i x) := by
  intro j m
  simp [flip,show i ≠ j from by grind]

theorem outside (e : i ∉ l) : parity l (flip i x) = parity l x := by
  induction l
  · rfl
  rename_i j l ih
  simp only [List.mem_cons,not_or] at e
  simp [parity,ih e.2,flip,e.1]

theorem inside (d : l.Nodup) (m : i ∈ l) : parity l (flip i x) = !parity l x := by
  induction l
  · contradiction
  rename_i j l ih
  obtain ⟨a,b⟩ := List.nodup_cons.mp d
  rcases List.mem_cons.mp m with rfl|k
  · rw [parity,parity,outside a]
    simp [flip]
  rw [parity,parity,ih b k]
  simp [flip,show i ≠ j from by grind]

theorem Heard.sensitive {f : (I → Bool) → Y} (h : Heard g n f)
    (d : l.Nodup) (k : ∀ i ∈ l, ∀ x, f (flip i x) ≠ f x) : l.length ≤ n := by
  obtain ⟨r,y,a,b⟩ := h.constant (fun _ => false)
  apply Nat.le_trans _ a
  apply d.length_le_of_subset
  intro i m
  exact Classical.byContradiction fun e => k i m y (b _ (agree e))

theorem parity_cost (d : l.Nodup) (h : Heard g n (parity l)) : l.length ≤ n := by
  apply h.sensitive d
  intro i m y
  rw [inside d m]
  simp

theorem Distributed.crossing {f : (I → Bool) → I → Y} (h : Distributed g n f)
    (d : l.Nodup) (k : ∀ i ∈ l, ∀ x, ∃ j, i ≠ j ∧ f (flip i x) j ≠ f x j) :
    l.length ≤ n := by
  obtain ⟨r,y,a,b⟩ := h.independent (fun _ => false)
  apply Nat.le_trans _ a
  apply d.length_le_of_subset
  intro i m
  obtain ⟨j,u,v⟩ := k i m y
  exact Classical.byContradiction fun e => v (b _ (agree e) j (by simp [flip,u]))

theorem routing {route : I → I} (d : l.Nodup)
    (k : ∀ i ∈ l, ∃ j, i ≠ j ∧ route j = i)
    (h : Distributed g n (fun (x : I → Bool) j => x (route j))) : l.length ≤ n := by
  apply h.crossing d
  intro i m y
  obtain ⟨j,a,b⟩ := k i m
  exact ⟨j,a,by simp [b,flip]⟩

end Pinwheel.Collective.Flow.Question
