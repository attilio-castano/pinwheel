import Pinwheel.Collective.CoverBound

/-! Attain the two-party bound and compare with separate suppliers
who must answer simultaneously without seeing the question. -/
namespace Pinwheel.Collective.Conversation

variable {A B : Type} {n : Nat}

abbrev Sender (A B : Type) := (A → Bool) ⊕ (B → Bool)

def choose (p : Sender A B) : Tree A B → Tree A B → Tree A B :=
  Sum.elim Tree.ask Tree.reply p

def first (v : Bool) (rest : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cases v rest

def frame : (n : Nat) → (Fin n → Sender A B) → ((Fin n → Bool) → Tree A B) → Tree A B
  | 0, _, k => k Fin.elim0
  | n+1, p, k =>
    let child := fun b => frame n (fun i => p i.succ) (fun xs => k (first b xs))
    choose (p 0) (child false) (child true)

def bit (p : Sender A B) (b : B) (a : A) := Sum.elim (· a) (· b) p

theorem select (p : Sender A B) (k : Bool → Tree A B) (b : B) (a : A) :
    (choose p (k false) (k true)).read b a = (k (bit p b a)).read b a := by
  cases p <;> rename_i f
  · cases e : f a <;> simp [choose, Tree.read, bit, e]
  cases e : f b <;> simp [choose, Tree.read, bit, e]

theorem decode (p : Fin n → Sender A B) (k : (Fin n → Bool) → Tree A B)
    (b : B) (a : A) :
    (frame n p k).read b a = (k (fun i => bit (p i) b a)).read b a := by
  induction n
  · have e : (Fin.elim0 : Fin 0 → Bool) = fun i => bit (p i) b a := by funext i; exact Fin.elim0 i
    rw [frame, e]
  rename_i n ih
  let child := fun v => frame n (fun i => p i.succ) (fun xs => k (first v xs))
  rw [frame, select (p 0) child]
  unfold child
  rw [ih]
  congr 2
  funext i
  cases i using Fin.cases <;> rfl

theorem cost (p : Fin n → Sender A B) (k : (Fin n → Bool) → Tree A B) {d : Nat}
    (size : ∀ xs, (k xs).depth = d) : (frame n p k).depth = n+d := by
  induction n
  · simp [frame, size]
  rename_i n ih
  rw [frame]
  have child : ∀ v, (frame n (fun i => p i.succ) (fun xs => k (first v xs))).depth = n+d :=
    fun _ => ih _ _ (fun _ => size _)
  cases h : p 0 <;> simp [choose, Tree.depth, child, Nat.succ_add]

end Pinwheel.Collective.Conversation

namespace Pinwheel.Collective.Coverage

open Conversation

variable {n m : Nat}

def mul (x : Fin n → Bool) (a : Matrix n m) (j : Fin m) :=
  (List.finRange n).any fun i => x i && a i j

def accept (y : BitVec m) (out : Fin m → Bool) :=
  (List.finRange m).all fun j => (!y[j.val]) || out j

def exchange (n m : Nat) : Exchange n m :=
  frame n (fun i => .inl fun q => q.1[i.val]) fun x =>
    frame m (fun j => .inr fun a => mul x a j) fun out =>
      .finish fun q => accept q.2 out

theorem exchange_exact (n m : Nat) : Correct (exchange n m) := by
  intro a q
  rw [exchange, decode, decode]
  simp [Tree.read, bit, accept, mul, Covered]
  grind

theorem exchange_cost (n m : Nat) : (exchange n m).depth = n+m := by
  unfold exchange
  apply cost
  intro xs
  simpa using cost (A := Query n m) (B := Matrix n m) (d := 0) (n := m)
    (fun j => .inr fun a => mul xs a j)
    (fun out => .finish fun q => accept q.2 out) (fun _ => rfl)

def unit (i : Fin n) : BitVec n := 1#n <<< i.val

@[simp] theorem probe_bit (i k : Fin n) : (unit i)[k.val] = true ↔ k = i := by
  simp [unit, BitVec.getElem_shiftLeft, BitVec.getElem_one]
  omega

theorem isolate (i : Fin n) (j : Fin m) (a : Matrix n m) :
    Covered (unit i, unit j) a ↔ a i j := by
  simp [Covered]

/-- Fix all other rows, even revealing them to the decoder.
One query-blind simultaneous sender still needs m bits. -/
theorem separate {k : Nat} (i : Fin n) (others : Matrix n m)
    (offer : BitVec m → Fin (2^k)) (read : Query n m → Fin (2^k) → Bool)
    (good : ∀ q r, read q (offer r) = true ↔ Covered q
      (fun h j => if h = i then r[j.val] else others h j)) : m ≤ k := by
  let send := fun x : Fin (2^m) => offer (BitVec.ofFin x)
  have inj : Function.Injective send := by
    intro u v eq
    suffices same : BitVec.ofFin u = BitVec.ofFin v from congrArg BitVec.toFin same
    apply BitVec.eq_of_getElem_eq
    intro j small
    let q : Query n m := (unit i, unit ⟨j, small⟩)
    have same := congrArg (read q) eq
    unfold q send at same
    apply Bool.eq_iff_iff.mpr
    simpa [good, isolate] using (Bool.eq_iff_iff.mp same)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have nd : ((List.finRange (2^m)).map send).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (inj eq)) (List.nodup_finRange _)
  have h := nd.length_le_of_subset (l₂ := List.finRange (2^k)) (fun x _ => List.mem_finRange x)
  simpa using h

end Pinwheel.Collective.Coverage
