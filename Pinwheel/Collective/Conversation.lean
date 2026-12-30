import Std

/-! A rank bound for deterministic binary conversations, developed
directly over Bool. Senders may depend on the entire transcript.
Only the requester needs to return the answer. -/
namespace Pinwheel.Collective.Conversation

variable {A B : Type} {fs gs : List (A → Bool)} {f g : A → Bool}

def add (f g : A → Bool) := fun a => f a ^^ g a

inductive Span (fs : List (A → Bool)) : (A → Bool) → Prop
  | zero : Span fs (fun _ => false)
  | row {x : A → Bool} (mem : x ∈ fs) : Span fs x
  | sum {x y : A → Bool} (left : Span fs x) (right : Span fs y) : Span fs (add x y)

namespace Span

theorem morph {T : (A → Bool) → (B → Bool)} {hs : List (B → Bool)}
    (h : Span fs f) (empty : T (fun _ => false) = fun _ => false)
    (plus : ∀ x y, T (add x y) = add (T x) (T y))
    (base : ∀ x ∈ fs, Span hs (T x)) : Span hs (T f) := by
  induction h
  · rw [empty]
    exact .zero
  · exact base _ (by assumption)
  rw [plus]
  exact .sum (by assumption) (by assumption)

theorem enlarge (h : Span fs f) (sub : fs ⊆ gs) : Span gs f :=
  h.morph (T := id) rfl (fun _ _ => rfl) (fun _ mem => .row (sub mem))

def mask (p f : A → Bool) := fun a => p a && f a

theorem masked (h : Span fs f) (p : A → Bool) : Span (fs.map (mask p)) (mask p f) := by
  apply h.morph
  · funext a
    simp [mask]
  · intro x y
    funext a
    simp [mask, add, Bool.and_xor_distrib_left]
  exact fun _ m => .row (List.mem_map_of_mem m)

theorem pivot (h : Span fs f) {a : A} (atA : f a) : ∃ x ∈ fs, x a = true := by
  induction h
  · contradiction
  · exact ⟨_, by assumption, atA⟩
  rename_i x y _ _ ih jh
  by_cases q : x a
  · exact ih q
  exact jh (by simpa [add, q] using atA)

def clear (a : A) (g x : A → Bool) := fun b => x b ^^ (g b && x a)

private theorem clear_add (a : A) (p x y : A → Bool) :
    clear a p (add x y) = add (clear a p x) (clear a p y) := by
  funext b
  simp only [clear, add, Bool.and_xor_distrib_left]
  rw [Bool.xor_assoc, Bool.xor_assoc, Bool.xor_left_comm (y b)]

theorem prune (h : Span (fs ++ g :: gs) f) {a : A} (pivot : g a) (atA : f a = false) :
    Span ((fs ++ gs).map (clear a g)) f := by
  have eq : clear a g f = f := by funext b; simp [clear, atA]
  rw [← eq]
  refine h.morph ?_ (clear_add a g) ?_
  · funext b
    simp [clear]
  intro x mem
  simp only [List.mem_append, List.mem_cons] at mem
  by_cases e : x = g
  · rw [e, show clear a g g = fun _ => false by funext b; simp [clear, pivot]]
    exact .zero
  apply Span.row
  apply List.mem_map_of_mem
  grind

/-- Evaluate the j-th column on the i-th row. A one on every
diagonal and zero below it require at least n generators. -/
theorem triangular {n : Nat} (row : Fin n → A) (col : Fin n → A → Bool)
    (inSpan : ∀ j, Span fs (col j))
    (diagonal : ∀ i, col i (row i))
    (below : ∀ i j, col j (row i) → i.val ≤ j.val) :
    n ≤ fs.length := by
  induction n generalizing fs
  · exact Nat.zero_le _
  rename_i n ih
  obtain ⟨p, mem, yes⟩ := (inSpan _).pivot (diagonal (Fin.last n))
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem mem
  have zero : ∀ j : Fin n, col j.castSucc (row (Fin.last n)) = false := by
    intro j
    apply Bool.eq_false_iff.mpr
    intro one
    have le := below _ _ one
    simp at le
    omega
  have h := ih (fun i => row i.castSucc) (fun i => col i.castSucc)
    (fun j => (inSpan _).prune yes (zero j))
    (fun i => diagonal _) (fun i j => below _ _)
  simpa [Nat.add_assoc] using Nat.succ_le_succ h

end Span

/-- At each internal vertex the transcript so far determines
which party sends one bit. At a leaf the requester may still
use its entire local input to give the answer. -/
inductive Tree (A B : Type)
  | finish (answer : A → Bool)
  | ask (send : A → Bool) (no yes : Tree A B)
  | reply (send : B → Bool) (no yes : Tree A B)

namespace Tree

def read : Tree A B → B → A → Bool
  | .finish answer, _, a => answer a
  | .ask send l r, b, a => if send a then r.read b a else l.read b a
  | .reply send l r, b, a => if send b then r.read b a else l.read b a

def depth : Tree A B → Nat
  | .finish _ => 0
  | .ask _ l r | .reply _ l r => max l.depth r.depth + 1

def basis : Tree A B → List (A → Bool)
  | .finish answer => [answer]
  | .ask send l r =>
      l.basis.map (Span.mask (fun a => !send a)) ++ r.basis.map (Span.mask send)
  | .reply _ l r => l.basis ++ r.basis

theorem columns (t : Tree A B) (b : B) : Span t.basis (t.read b) := by
  induction t
  · exact .row (List.mem_cons_self ..)
  · rename_i send l r ih jh
    have e : (ask send l r).read b = add (Span.mask (fun a => !send a) (l.read b))
        (Span.mask send (r.read b)) := by
      funext a
      cases h : send a <;> simp [read, Span.mask, add, h]
    rw [e, basis]
    exact .sum ((ih.masked _).enlarge (List.subset_append_left _ _))
      ((jh.masked _).enlarge (List.subset_append_right _ _))
  rename_i send l r ih jh
  cases h : send b
  · have e : (reply send l r).read b = l.read b := by funext a; simp [read, h]
    rw [e, basis]
    exact ih.enlarge (List.subset_append_left _ _)
  have e : (reply send l r).read b = r.read b := by funext a; simp [read, h]
  rw [e, basis]
  exact jh.enlarge (List.subset_append_right _ _)

theorem size (t : Tree A B) : t.basis.length ≤ 2^t.depth := by
  induction t
  · simp [basis, depth]
  all_goals rename_i send l r ih jh
  all_goals
    have left := Nat.le_trans ih
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left l.depth r.depth))
  all_goals
    have right := Nat.le_trans jh
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right l.depth r.depth))
  all_goals simp only [basis, depth, List.length_append, List.length_map, Nat.pow_succ]
  all_goals omega

theorem bound {n : Nat} (t : Tree A B) (row : Fin n → A) (col : Fin n → A → Bool)
    (inSpan : ∀ j, Span t.basis (col j))
    (diagonal : ∀ i, col i (row i))
    (below : ∀ i j, col j (row i) → i.val ≤ j.val) :
    n ≤ 2^t.depth :=
  Nat.le_trans (Span.triangular row col inSpan diagonal below) t.size

end Tree

end Pinwheel.Collective.Conversation
