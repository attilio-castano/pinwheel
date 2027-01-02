import Std

/-! Four transmitted table bits per pair of events. X low advances
the table engine, Y high samples its data. All times are raw ticks
in the faster clock domain. -/
namespace Pinwheel.Collective.Lookup

/-- A continuous suffix of the frame is active on X. A zero opens
it as soon as the one-slow-tick boundary ends. A one delays it by d.
The fourth hit has to fit, a fifth may not fit, and a late frame must
leave the engine ready in time for the earliest possible next frame. -/
structure Frame (k d p h period : Nat) : Prop where
  clock : 0 < k
  shift : k ≤ d
  high : 1 ≤ h
  cycle : h + 3 ≤ p
  aligned : k ∣ period
  fourth : k + d + 3*p < period
  noFifth : period ≤ k + 4*p
  next : d + 4*p ≤ period

/-- The data accompanying event j holds through e + j*p + h + 2.
The next tick is the cell boundary with no data. Index zero has
only an upper bound here, a relaxation for the lower bound. -/
structure Reads (e p h t j : Nat) : Prop where
  index : j < 4
  hold : t ≤ e + j*p + h + 2
  start : j = 0 ∨ e + j*p + h + 4 ≤ t + p

variable {k d p h period u v i j m n : Nat}

private theorem adjacent (f : Frame k d p h period)
    (a : Reads k p h u i) (b : Reads (k+d) p h u j) (ne : i ≠ j) :
    i = j + 1 := by
  obtain ⟨_, _, _, _, _, fourth, tail, _⟩ := f
  obtain ⟨_, stopA, startA⟩ := a
  obtain ⟨_, stopB, startB⟩ := b
  by_cases step : i < j
  · have := Nat.mul_le_mul_right p step
    rw [Nat.succ_mul] at this
    omega
  by_cases leap : j + 2 ≤ i
  · have := Nat.mul_le_mul_right p leap
    rw [Nat.add_mul] at this
    omega
  omega

private theorem increasing (a : Reads k p h u i) (b : Reads k p h v m)
    (order : u < v) (ne : i ≠ m) : i < m := by
  obtain ⟨_, _, start⟩ := a
  have := b.hold
  apply Nat.lt_of_not_ge
  intro diff
  have prod := Nat.mul_le_mul_right p (show m.succ ≤ i by omega)
  rw [Nat.succ_mul] at prod
  omega

/-- Any permutation of the four independent truth bits is allowed.
Y high begins at u or v and lasts until the next frame. A receiver
that must not reread the earlier window and must be ready after
either window has period−u ≤ rearm ≤ period+u−v, hence v ≤ 2u. -/
theorem lower (f : Frame k d p h period) (order : u < v) (reset : v ≤ 2*u)
    (ai : Reads k p h u i) (aj : Reads (k+d) p h u j)
    (am : Reads k p h v m) (an : Reads (k+d) p h v n)
    (distinct : i ≠ j ∧ i ≠ m ∧ i ≠ n ∧ j ≠ m ∧ j ≠ n ∧ m ≠ n) :
    24 ≤ period := by
  have ⟨nij, nim, nin, njm, njn, nmn⟩ := distinct
  have left := adjacent f ai aj nij
  have right := adjacent f am an nmn
  have later := increasing ai am order nim
  have result : i = 1 ∧ j = 0 ∧ m = 3 ∧ n = 2 := by
    have := am.index
    omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ := result
  obtain ⟨_, shift, high, cycle, aligned, fourth, tail, next⟩ := f
  have a := aj.hold
  have b := am.start
  simp only [Nat.zero_mul] at a
  by_cases big : 4 ≤ k
  · omega
  have small : k = 3 := by omega
  subst k
  omega

/-- Both 4:1 senders step together. First X low for A=0 and A=1.
The first Y high for B=1 is eight clocks earlier than for B=0. -/
def openX (a : Bool) : Nat := if a then 8 else 4
def openY (b : Bool) : Nat := if b then 12 else 20

/-- Queue order, with column zero sent first. -/
def column (a b : Bool) : Nat := 3 - (a.toNat + 2*b.toNat)

theorem frame : Frame 4 4 5 2 24 := by
  constructor <;> decide

/-- Four C events (stride five), one D event (stride twelve).
Each engine leaves the current suffix before accepting another event,
then becomes eligible by the first active tick of the next frame. -/
theorem rearm (a b c d : Bool) :
    openX a + 15 < 24 ∧ 24 ≤ openX a + 20 ∧ openX a + 20 ≤ 24 + openX c ∧
    openY b < 24 ∧ 24 ≤ openY b + 12 ∧ openY b + 12 ≤ 24 + openY d := by
  decide +revert +kernel

/-- The first bit of each subsequent table appears one boundary
clock after the hold on the preceding table ends. -/
def available (prev a : Bool) (i : Nat) : Nat :=
  if i = 0 then (openX prev + 15 + 6) - 24 else openX a + (i-1)*5 + 6

def expires (a : Bool) (i : Nat) := openX a + i*5 + 4

/-- Exact selection, excluding the boundaries. The first table can
also use this result when its first bit is valid by tick one. -/
theorem unique (prev a b : Bool) (j : Fin 4) :
    (available prev a j ≤ openY b ∧ openY b ≤ expires a j) ↔ j.val = column a b := by
  decide +revert +kernel

def payload (f : Bool → Bool → Bool) : List Bool :=
  [f true true, f false true, f true false, f false false]

theorem selected (f : Bool → Bool → Bool) (prev a b : Bool) (j : Fin 4)
    (start : available prev a j ≤ openY b) (hold : openY b ≤ expires a j) :
    (payload f)[j.val]? = some (f a b) := by
  rw [(unique prev a b j).mp ⟨start, hold⟩]
  cases a <;> cases b <;> rfl

/-- To support every vector of n independent tables, a fixed-length
message carrying the tables must contain at least 4n bits. Even a
decoder that gets both addresses for free and only handles constant
address streams can reconstruct the entire input. -/
theorem capacity {n k : Nat} (send : Fin (2^(4*n)) → Fin (2^k))
    (decode : Fin (2^k) → Bool → Bool → Fin n → Bool)
    (good : ∀ table a b j, decode (send table) a b j =
      (BitVec.ofFin table).getLsbD (4*j.val + 2*a.toNat + b.toNat)) :
    4*n ≤ k := by
  have nd : ((List.finRange (2^(4*n))).map send).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp (fun {x y} ne eq => ne ?_) (List.nodup_finRange _)
    suffices BitVec.ofFin x = BitVec.ofFin y from congrArg BitVec.toFin this
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    have address : ∃ a b : Bool, i = 4*(i/4) + 2*a.toNat + b.toNat := by
      refine ⟨decide (2 ≤ i%4), decide (i%2 = 1), ?_⟩
      by_cases x : 2 ≤ i%4 <;> by_cases y : i%2 = 1 <;> simp [x, y] <;> omega
    obtain ⟨a,b,idx⟩ := address
    let j : Fin n := ⟨i / 4, by omega⟩
    have z := (good x a b j).symm
    rw [eq, good] at z
    rw [idx]
    exact z
  have h := nd.length_le_of_subset (l₂ := List.finRange (2^k)) (fun x _ => List.mem_finRange x)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa using h

end Pinwheel.Collective.Lookup
