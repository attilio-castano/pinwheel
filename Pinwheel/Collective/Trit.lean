import Pinwheel.Collective.Comparison
import Pinwheel.Collective.Compatibility
import Pinwheel.Collective.TranscriptRank
import Pinwheel.Collective.CoverProtocol

/-! The cost of a deterministic binary conversation about paired
needs and supplies. The entire ternary word can be packed. -/
namespace Pinwheel.Collective.Compatibility.Pair

open Blackboard Conversation

variable {r k d : Nat}

/-- Little-endian radix encoding. -/
def rank (r : Nat) : (k : Nat) → (Fin k → Fin (r+1)) → Fin ((r+1)^k)
  | 0, _ => ⟨0, by simp⟩
  | k+1, f =>
    let q := rank r k (fun j => f j.succ)
    ⟨(f 0).val + (r+1)*q.val, by
      have h := Nat.mul_le_mul_left (r+1) (show q.val+1 ≤ (r+1)^k from q.isLt)
      rw [Nat.mul_succ] at h
      rw [Nat.pow_succ, Nat.mul_comm ((r+1)^k)]
      omega⟩

theorem digits_rank (f : Fin k → Fin (r+1)) : digits r k (rank r k f) = f := by
  induction k
  · exact funext fun j => Fin.elim0 j
  rename_i k ih
  have eq : next (rank r (k+1) f) = rank r k (fun j => f j.succ) := by
    apply Fin.ext
    simp [next, rank, Nat.add_mul_div_left, Nat.div_eq_of_lt (f 0).isLt]
  funext i
  cases i using Fin.cases
  · apply Fin.ext
    simp [digits, rank, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
  rename_i i
  simp [digits, eq, ih]

theorem rank_digits (i : Fin ((r+1)^k)) : rank r k (digits r k i) = i :=
  digits_injective r k (digits_rank _)

theorem rank_mono (f g : Fin k → Fin (r+1)) (le : ∀ i, f i ≤ g i) :
    (rank r k f).val ≤ (rank r k g).val := by
  induction k
  · exact Nat.le_refl _
  rename_i k ih
  rw [rank, rank]
  exact Nat.add_le_add (le 0) (Nat.mul_le_mul_left _ (ih _ _ fun i => le i.succ))

def trit : Role → Fin 3
  | .need => 0
  | .neutral => 1
  | .supply => 2

def role (q : Fin 3) : Role :=
  if q = 0 then .need else if q = 1 then .neutral else .supply

theorem cancel : ∀ q, trit (role q) = q := by decide +kernel

theorem unrank (r : Role) : role (trit r) = r := by cases r <;> rfl

def Accept (a b : Local k) := ∀ j, 2 ≤ (trit (a j)).val + (trit (b j)).val

def result (a b : Local k) := decide (∀ j, 2 ≤ (trit (a j)).val + (trit (b j)).val)

def inputs (a b : Local k) : Profile 2 k := fun i => if i = 0 then a else b

theorem verdict (a b : Local k) : result a b ↔ Accept a b := decide_eq_true_iff

theorem same (x : Profile 2 k) : Good x ↔ Accept (x 0) (x 1) := by
  unfold Good Accept
  apply forall_congr'
  intro j
  rw [Fin.exists_fin_two, Fin.exists_fin_two]
  cases x 0 j <;> cases x 1 j <;> decide

abbrev Word (k : Nat) := Fin (3^k)

def row (i : Word k) : Local k :=
  fun j => role ⟨2-(digits 2 k i j).val, by omega⟩

def col (i : Word k) : Local k := fun j => role (digits 2 k i j)

def column (i : Word k) : Local k → Bool := fun a => result a (col i)

theorem triangular (i j : Word k) :
    column j (row i) ↔ ∀ t, digits 2 k i t ≤ digits 2 k j t := by
  rw [column, verdict, Accept]
  apply forall_congr'
  intro t
  simp only [row, col, cancel]
  omega

theorem diagonal (i : Word k) : column i (row i) := by
  exact (triangular i i).mpr fun _ => Fin.le_refl _

theorem below (i j : Word k) (yes : column j (row i)) : i.val ≤ j.val := by
  have q := rank_mono _ _ ((triangular i j).mp yes)
  rwa [rank_digits, rank_digits] at q

abbrev Talk (k : Nat) := Tree (Local k) (Local k)

def Correct (t : Talk k) := ∀ b a, t.read b a ↔ Good (inputs a b)

theorem privateAnswer {t : Talk k} (ok : Correct t) : 3^k ≤ 2^t.depth := by
  refine Tree.bound t row column ?_ diagonal below
  intro j
  have id : column j = t.read (col j) := by
    funext a
    rw [Bool.eq_iff_iff, column, verdict, ok, same]
    rfl
  rw [id]
  exact Tree.columns t _

theorem commonRank {u : Plan 2 (Local k)} (ok : u.Correct Good)
    (room : Plan.fits 1 u d) : 2*3^k ≤ 2^d+1 := by
  refine Plan.both (by decide) ok room 0 row (fun j _ => col j) column ?_ diagonal below
  intro j a
  rw [column, verdict, same]
  rfl

theorem commonAnswer {u : Plan 2 (Local k)}
    (ok : u.Correct Good) (room : Plan.fits 1 u (d+1)) : 3^k ≤ 2^d := by
  have h := commonRank ok room
  rw [Nat.pow_succ] at h
  omega

def index (a : Local k) := rank 2 k (trit ∘ a)

def promote (fits : 3^k ≤ 2^d) (a : Local k) : Fin (2^d) :=
  ⟨(index a).val, Nat.lt_of_lt_of_le (index a).isLt fits⟩

def digit (u : Fin 2) := u == 1

def pack (fits : 3^k ≤ 2^d) (a : Local k) :=
  digit ∘ digits 1 d (promote fits a)

def number (word : Fin d → Bool) : Fin (2^d) :=
  rank 1 d (fun i => if word i then 1 else 0)

def unpack (k : Nat) (word : Fin d → Bool) : Local k :=
  if h : (number word).val < 3^k then col ⟨(number word).val, h⟩ else fun _ => .neutral

theorem numbered (fits : 3^k ≤ 2^d) (a : Local k) :
    number (pack fits a) = promote fits a := by
  have inv : ∀ u : Fin 2, (if digit u then 1 else 0) = u := by decide +kernel
  refine Eq.trans ?_ (rank_digits (r := 1) (promote fits a))
  apply congrArg (rank 1 d)
  funext j
  exact inv _

theorem unpacked (fits : 3^k ≤ 2^d) (a : Local k) : unpack k (pack fits a) = a := by
  have lt : (number (pack fits a)).val < 3^k := by rw [numbered]; exact (index a).isLt
  rw [unpack, dif_pos lt]
  have eq : (⟨(number (pack fits a)).val, lt⟩ : Word k) = index a := by
    apply Fin.ext
    simp [numbered, promote]
  rw [eq]
  funext j
  simp [col, index, digits_rank, unrank]

def oneWay (fits : 3^k ≤ 2^d) : Talk k :=
  frame d (fun i => .inr (fun b => pack fits b i)) fun word =>
    .finish (fun a => result a (unpack k word))

theorem attained (fits : 3^k ≤ 2^d) : Correct (oneWay fits) ∧ (oneWay fits).depth = d := by
  constructor
  · intro b a
    rw [oneWay, decode, Tree.read]
    change result a (unpack k (pack fits b)) ↔ _
    rw [unpacked, verdict, same]
    rfl
  unfold oneWay
  apply cost (d := 0)
  intro word
  rfl

def broadcast (i : Fin r) {α : Type} (f : α → Bool)
    (no yes : Plan r α) : Plan r α :=
  .step (w := 1) ⟨fun _ => i, fun _ => f⟩ no yes

def send {α : Type} (i : Fin r) :
    (d : Nat) → (α → Fin d → Bool) → ((Fin d → Bool) → Plan r α) → Plan r α
  | 0, _, ack => ack Fin.elim0
  | d+1, data, ack =>
    let child := fun b => send i d (fun a j => data a j.succ) (fun xs => ack (first b xs))
    broadcast i (fun a => data a 0) (child false) (child true)

variable {α : Type}

theorem broadcastRead (i : Fin r) (f : α → Bool) (child : Bool → Plan r α)
    (x : Input r α) (j : Fin r) :
    (broadcast i f (child false) (child true)).read x j = (child (f (x i))).read x j := by
  unfold broadcast
  rw [Plan.read]
  simp [Poll.joined, Poll.active]
  cases f (x i) <;> rfl

theorem sendRead (i : Fin r) (f : α → Fin d → Bool) (child : (Fin d → Bool) → Plan r α)
    (x : Input r α) (j : Fin r) :
    (send i d f child).read x j = (child (f (x i))).read x j := by
  induction d
  · have e : (Fin.elim0 : Fin 0 → Bool) = f (x i) := by funext j; exact Fin.elim0 j
    rw [send, e]
  rename_i d ih
  let go := fun b => send i d (fun a j => f a j.succ) (fun xs => child (first b xs))
  rw [send, broadcastRead i _ go]
  unfold go
  rw [ih]
  have eq : first (f (x i) 0) (fun j => f (x i) j.succ) = f (x i) := by
    funext q
    cases q using Fin.cases <;> rfl
  rw [eq]

theorem sendFits (i : Fin r) (f : α → Fin d → Bool) (child : (Fin d → Bool) → Plan r α)
    (small : ∀ word, Plan.fits 1 (child word) 1) :
    Plan.fits 1 (send i d f child) (d+1) := by
  induction d
  · exact small _
  rename_i d ih
  rw [send]
  exact ⟨Nat.le_refl _, ih _ _ (fun _ => small _), ih _ _ (fun _ => small _)⟩

def bothWays (fits : 3^k ≤ 2^d) : Plan 2 (Local k) :=
  send 1 d (pack fits) fun word =>
    broadcast 0 (fun a => result a (unpack k word))
      (.leaf fun _ _ => false) (.leaf fun _ _ => true)

theorem sufficient (fits : 3^k ≤ 2^d) :
    (bothWays fits).Correct Good ∧ Plan.fits 1 (bothWays fits) (d+1) := by
  constructor
  · intro x i
    rw [bothWays, sendRead, unpacked]
    let ack := fun b => Plan.leaf (r := 2) (α := Local k) (fun _ _ => b)
    rw [broadcastRead 0 _ ack]
    exact (verdict _ _).trans (same x).symm
  exact sendFits _ _ _ (fun _ => ⟨Nat.le_refl _, trivial, trivial⟩)

theorem oneIff (k d : Nat) :
    (∃ t : Talk k, Correct t ∧ t.depth ≤ d) ↔ 3^k ≤ 2^d := by
  constructor
  · rintro ⟨t, ok, room⟩
    exact Nat.le_trans (privateAnswer ok) (Nat.pow_le_pow_right (by decide) room)
  intro fits
  exact ⟨_, (attained fits).1, Nat.le_of_eq (attained fits).2⟩

theorem bothIff (k d : Nat) :
    (∃ u : Plan 2 (Local k), u.Correct Good ∧ Plan.fits 1 u (d+1)) ↔ 3^k ≤ 2^d := by
  constructor
  · rintro ⟨u, ok, room⟩
    exact commonAnswer ok room
  exact fun fits => ⟨_, sufficient fits⟩

theorem size62 : 2^98 < 3^62 ∧ 3^62 ≤ 2^99 := by
  decide +kernel

set_option exponentiation.threshold 7000 in
theorem size4096 : 2^6492 < 3^4096 ∧ 3^4096 ≤ 2^6493 := by
  decide +kernel

/-- Cost of supplying one local machine. A query-independent
encoder must distinguish every ternary word before the exchange
starts. The decoder may simulate all subsequent interactions and
has the other word for free. -/
theorem localBound (encode : Local k → Fin (2^d))
    (read : Fin (2^d) → Local k → Bool)
    (ok : ∀ a b, read (encode a) b ↔ Accept a b) : 3^k ≤ 2^d := by
  refine Comparison.payload_bound (fun i : Word k => encode (row i))
    (fun msg j => read msg (col j)) true ?_ ?_
  · exact fun i => (ok _ _).mpr ((verdict _ _).mp (diagonal i))
  intro i j different
  by_cases h : read (encode (row i)) (col j)
  · right
    intro e
    have ij := below i j ((verdict _ _).mpr ((ok _ _).mp h))
    have ji := below j i ((verdict _ _).mpr ((ok _ _).mp e))
    omega
  exact Or.inl h

/- One fixed-schedule input port cannot even inject a local
word in time to beat the 31-party serial threshold. Restrict
all but two parties to neutral to apply this comparison. -/
set_option exponentiation.threshold 7000 in
theorem onePort {calls : Nat} (time : 248*calls ≤ 20480)
    (encode : Local 4096 → Fin (2^(64*calls)))
    (read : Fin (2^(64*calls)) → Local 4096 → Bool)
    (ok : ∀ a b, read (encode a) b ↔ Accept a b) : False := by
  have lt := Nat.lt_of_lt_of_le size4096.1 (localBound encode read ok)
  have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp lt
  omega

end Pinwheel.Collective.Compatibility.Pair
