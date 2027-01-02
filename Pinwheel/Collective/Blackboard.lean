import Std

/-! Communication on an ideal pulled-up line. In one round w
private predicates contribute to a common OR. With w=1 this is
a public bit sent by one designated party. Sender identities,
predicates, later rounds and stopping may depend on the whole
transcript. A leaf can still use the answering party's input.

For counting only, refine a low outcome by the index of the first
active sink. This index is never revealed to the protocol. -/
namespace Pinwheel.Collective.Blackboard

abbrev Input (r : Nat) (α : Type) := Fin r → α

def replace (x y : Input r α) (i : Fin r) : Input r α :=
  fun j => if j = i then y j else x j

structure Poll (r w : Nat) (α : Type) where
  who : Fin w → Fin r
  send : Fin w → α → Bool

variable {α : Type} {r w d : Nat} {x y : Input r α}

namespace Poll

def active (p : Poll r w α) (x : Input r α) (k : Fin w) := p.send k (x (p.who k))

def first (p : Poll r w α) (x : Input r α) :=
  (List.finRange w).find? (p.active x)

def low (p : Poll r w α) (x : Input r α) := (p.first x).isSome

def mark (p : Poll r w α) (x : Input r α) :=
  match p.first x with
  | none => 0
  | some k => k.val+1

theorem joined (p : Poll r w α) (x : Input r α) :
    p.low x = true ↔ ∃ j, p.active x j := by
  simp [low, first, List.find?_isSome]

theorem range (p : Poll r w α) (x : Input r α) : p.mark x ∈ List.range (w+1) := by
  unfold mark; split <;> simp <;> omega

theorem same {p : Poll r w α} (eq : p.mark x = p.mark y) : p.first x = p.first y := by
  unfold mark at eq
  cases hx : p.first x <;> cases hy : p.first y <;> simp [hx, hy] at eq ⊢
  exact Fin.ext eq

theorem mixedFirst {p : Poll r w α} (eq : p.mark x = p.mark y) (i : Fin r) :
    p.first (replace x y i) = p.first x := by
  have firstEq := same eq
  cases h : p.first x
  · have noneX := List.find?_eq_none.mp (show p.first x = none from h)
    have noneY := List.find?_eq_none.mp (firstEq.symm.trans h)
    apply List.find?_eq_none.mpr
    intro j mem
    unfold active replace
    split
    · exact noneY j mem
    exact noneX j mem
  rename_i j
  obtain ⟨a, u, hu, eu, before⟩ := List.find?_eq_some_iff_getElem.mp h
  obtain ⟨b, v, hv, ev, earlier⟩ := List.find?_eq_some_iff_getElem.mp (firstEq.symm.trans h)
  have sameIndex : u = v := by simpa using congrArg Fin.val (eu.trans ev.symm)
  subst v
  apply List.find?_eq_some_iff_getElem.mpr
  constructor
  · unfold active replace
    split <;> assumption
  refine ⟨_, hu, eu, ?_⟩
  intro t lt
  unfold active replace
  split
  · exact earlier t lt
  exact before t lt

theorem mix {p : Poll r w α} (eq : p.mark x = p.mark y) (i : Fin r) :
    p.low (replace x y i) = p.low x :=
  congrArg Option.isSome (mixedFirst eq i)

end Poll

inductive Plan (r : Nat) (α : Type)
  | leaf (answer : Fin r → α → Bool)
  | step {w : Nat} (p : Poll r w α) (quiet low : Plan r α)

namespace Plan

def read : Plan r α → Input r α → Fin r → Bool
  | .leaf f, x, i => f i (x i)
  | .step p l h, x, i => if p.low x then h.read x i else l.read x i

def code : Plan r α → Input r α → List Nat
  | .leaf _, _ => []
  | .step p l h, x => p.mark x :: (if p.low x then h.code x else l.code x)

def paths : Plan r α → List (List Nat)
  | .leaf _ => [[]]
  | @step _ _ slots _ l h =>
    (l.paths.map (0 :: ·)) ++ (List.finRange slots).flatMap fun k =>
      h.paths.map ((k.val+1) :: ·)

def fits (w : Nat) : Plan r α → Nat → Prop
  | .leaf _, _ => True
  | .step .., 0 => False
  | @step _ _ slots _ l h, d+1 => slots ≤ w ∧ fits w l d ∧ fits w h d

theorem listed (u : Plan r α) (x : Input r α) : u.code x ∈ u.paths := by
  induction u
  · simp [paths, code]
  rename_i slots p l h left right
  rw [paths, code, List.mem_append]
  cases e : p.first x
  · left
    simp [Poll.low, Poll.mark, e, left]
  rename_i k
  right
  apply List.mem_flatMap.mpr
  refine ⟨k, List.mem_finRange _, ?_⟩
  simp [Poll.low, Poll.mark, e, right]

theorem rectangle {u : Plan r α} (eq : u.code x = u.code y) (i : Fin r) :
    u.code (replace x y i) = u.code x := by
  induction u
  · rfl
  rename_i slots p l h left right
  simp only [code, List.cons.injEq] at eq
  have same : p.low x = p.low y := congrArg Option.isSome (Poll.same eq.1)
  have tag : p.mark (replace x y i) = p.mark x := by unfold Poll.mark; rw [Poll.mixedFirst eq.1]
  rw [code, code, Poll.mix eq.1, tag]
  rw [← same] at eq
  cases e : p.low x <;> simp [e] at eq ⊢
  · exact left eq.2
  exact right eq.2

theorem splice {u : Plan r α} (eq : u.code x = u.code y) (i j : Fin r) :
    u.read (replace x y i) j = if j = i then u.read y j else u.read x j := by
  induction u
  · by_cases e : j = i <;> simp [read, replace, e]
  rename_i slots p l h left right
  simp only [code, List.cons.injEq] at eq
  have same : p.low x = p.low y := congrArg Option.isSome (Poll.same eq.1)
  simp only [read, Poll.mix eq.1, ← same]
  rw [← same] at eq
  cases e : p.low x <;> simp [e] at eq ⊢
  · exact left eq.2
  exact right eq.2

theorem limit {u : Plan r α} (room : fits w u d) :
    u.paths.length ≤ (w+1)^d := by
  induction u generalizing d
  · simp [paths, Nat.one_le_pow, Nat.zero_lt_succ]
  rename_i slots p l h left right
  cases d
  · exact False.elim room
  rename_i d
  obtain ⟨le, sl, sh⟩ := room
  simp only [paths, List.length_append, List.length_map, List.length_flatMap, List.map_const',
    List.sum_replicate_nat, List.length_finRange]
  rw [Nat.pow_succ, Nat.mul_comm _ (w+1), Nat.add_mul, Nat.one_mul, Nat.add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul le (right sh)) (left sl)

def Correct (u : Plan r α) (P : Input r α → Prop) :=
  ∀ x i, u.read x i = true ↔ P x

variable {u : Plan r α} {P : Input r α → Prop}

theorem Correct.mix (ok : u.Correct P) (eq : u.code x = u.code y)
    (i : Fin r) : P (replace x y i) ↔ P y := by
  rw [← ok _ i, ← ok y i, splice eq]
  simp

theorem Correct.same (ok : u.Correct P) (two : 2 ≤ r) (eq : u.code x = u.code y) :
    P x ↔ P y := by
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  rw [← ok.mix eq i, ← ok x j, ← ok _ j, splice eq, if_neg (show j ≠ i by simp [i,j])]

/-- Each accepting profile in a fooling set needs its own
refined code. At least one additional code must reject. -/
theorem strict {n : Nat} (f : Fin n → Input r α) (accept : ∀ i, P (f i))
    (unique : ∀ i j, (∀ k, P (replace (f i) (f j) k)) →
      (∀ k, P (replace (f j) (f i) k)) → i = j)
    (reject : ¬P x) (two : 2 ≤ r) (ok : u.Correct P) (room : fits w u d) :
    n < (w+1)^d := by
  let g := fun i => u.code (f i)
  have inj : Function.Injective g := by
    intro i j eq
    exact unique i j (fun k => (ok.mix eq k).mpr (accept j))
      (fun k => (ok.mix eq.symm k).mpr (accept i))
  have nd : (u.code x :: (List.finRange n).map g).Nodup := by
    rw [List.nodup_cons]
    constructor
    · intro h
      obtain ⟨j, _, e⟩ := List.mem_map.mp h
      exact reject ((ok.same two e).mp (accept j))
    rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp (fun ne e => ne (inj e)) (List.nodup_finRange n)
  have sub : u.code x :: (List.finRange n).map g ⊆ u.paths := by
    intro code mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact listed _ _
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact listed _ _
  have := Nat.le_trans (nd.length_le_of_subset sub) (limit room)
  simpa [Nat.lt_iff_add_one_le] using this

end Plan

end Pinwheel.Collective.Blackboard
