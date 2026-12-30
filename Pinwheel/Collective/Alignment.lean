import Std

/-! Strictly ordered matches in any binary matrix. The worker carries just one bit. -/
namespace Pinwheel.Collective.Alignment

abbrev Row := Nat → Bool
abbrev Grid := Nat → Row

/-- Append a matched pair at (i,j) to a chain strictly above and left. -/
inductive Chain (B : Grid) : Nat → Nat → Nat → Prop where
  | empty (m n : Nat) : Chain B m n 0
  | more {m n i j k} (lt : i < m) (left : j < n) (hit : B i j = true)
      (prior : Chain B i j k) : Chain B m n (k+1)

structure Best (B : Grid) (m n k : Nat) : Prop where
  attained : Chain B m n k
  bound : ∀ t, Chain B m n t → t ≤ k

def right (b d a : Bool) := d || (a && !b)
def down (b d a : Bool) := a && (d || b)

def state (b d : Row) : Nat → Bool
  | 0 => true
  | n+1 => right (b n) (d n) (state b d n)

def row (b d : Row) (n : Nat) := down (b n) (d n) (state b d n)

def stream (B : Grid) : Nat → Row
  | 0 => fun _ => false
  | m+1 => row (B m) (stream B m)

def count (f : Row) : Nat → Nat
  | 0 => 0
  | n+1 => count f n + (f n).toNat

variable {B : Grid} {m n i j t k s : Nat} {b d a : Bool}

theorem exchange (d a) : (right true d a, down true d a) = (d,a) := by
  cases a <;> cases d <;> rfl

theorem sort (d a) : (right false d a, down false d a) = (d || a, d && a) := by
  cases a <;> cases d <;> rfl

theorem conserve (b d a) :
    (right b d a).toNat + (down b d a).toNat = d.toNat + a.toNat := by
  cases b <;> cases d <;> cases a <;> decide

theorem Chain.extend (c : Chain B i j k) (lt : i ≤ m) (left : j ≤ n) : Chain B m n k := by
  cases c
  · exact .empty _ _
  rename_i x y r hit prev lo hi; exact .more (Nat.lt_of_lt_of_le lo lt) (Nat.lt_of_lt_of_le hi left) hit prev

theorem Chain.last (c : Chain B (m+1) (n+1) k) :
    Chain B m (n+1) k ∨ Chain B (m+1) n k ∨
      (B m n = true ∧ ∃ s, k = s+1 ∧ Chain B m n s) := by
  cases c
  · exact .inl (.empty _ _)
  rename_i x y r hit prev lo hi
  by_cases up : x < m
  · exact .inl (.more up hi hit prev)
  by_cases before : y < n
  · exact .inr (.inl (.more lo before hit prev))
  have u : x = m := by omega
  have v : y = n := by omega
  subst x y; exact .inr (.inr ⟨hit,_,rfl,prev⟩)

theorem Best.noRows (B n) : Best B 0 n 0 := by
  refine ⟨.empty _ _,?_⟩
  intro t h; cases h <;> omega

theorem Best.noColumns (B m) : Best B m 0 0 := by
  refine ⟨.empty _ _,?_⟩
  intro t h; cases h <;> omega

theorem Best.corner (prior : Best B m n k) (above : Best B m (n+1) i)
    (left : Best B (m+1) n j) : Best B (m+1) (n+1) (max (max i j) (k+(B m n).toNat)) := by
  constructor
  · have both : Chain B (m+1) (n+1) (max i j) := by
      rcases Nat.le_total i j with le|le
      · rw [Nat.max_eq_right le]; exact left.attained.extend (by omega) (by omega)
      rw [Nat.max_eq_left le]; exact above.attained.extend (by omega) (by omega)
    rcases Nat.le_total (k+(B m n).toNat) (max i j) with le|le
    · rwa [Nat.max_eq_left le]
    rw [Nat.max_eq_right le]
    cases h : B m n
    · exact prior.attained.extend (by omega) (by omega)
    exact .more (Nat.lt_succ_self _) (Nat.lt_succ_self _) h prior.attained
  intro t c; rcases c.last with u|l|⟨hit,s,rfl,q⟩
  · have := above.bound _ u; omega
  · have := left.bound _ l; omega
  have := prior.bound _ q; rw [hit]; simp only [Bool.toNat_true]; omega

theorem carry (b d a) :
    (down b d a).toNat + (!a).toNat = d.toNat + (!(right b d a)).toNat := by
  cases a <;> cases b <;> cases d <;> decide

theorem gain (b d a) (k : Nat) :
    k+(!a).toNat+(down b d a).toNat =
      max (max (k+d.toNat) (k+(!a).toNat)) (k+b.toNat) := by
  cases a <;> cases b <;> cases d <;> simp [down] <;> omega

theorem difference (b d : Row) (n) :
    count (row b d) n = count d n + (!(state b d n)).toNat := by
  induction n
  · rfl
  rename_i n ih
  rw [count,show count d (n+1) = count d n + (d n).toNat by rfl,ih,state,row]
  have := carry (b n) (d n) (state b d n); omega

theorem count.blank (n) : count (fun _ => false) n = 0 := by
  induction n
  · rfl
  rename_i n ih; rw [count,ih]; rfl

theorem correct (B m n) : Best B m n (count (stream B m) n) := by
  induction m generalizing n
  · rw [stream,count.blank]; exact Best.noRows B n
  rename_i m ih
  induction n
  · exact Best.noColumns _ _
  rename_i n left
  have corner := Best.corner (ih n) (ih (n+1)) left
  simp only [count,stream,difference] at corner
  rw [stream,count,difference,row,gain]
  exact corner

theorem margin (B m n) :
    count (stream B (m+1)) n = count (stream B m) n + (!(state (B m) (stream B m) n)).toNat := by
  exact difference _ _ _

def border (B : Grid) (n : Nat) : Row := fun m => !state (B m) (stream B m) n

theorem dual (B m n) : count (border B n) m = count (stream B m) n := by
  induction m
  · rw [stream,count.blank]; rfl
  rename_i m ih; rw [count,ih,margin,border]

theorem finished (B m n) : Best B m n (count (border B n) m) := by
  rw [dual]; exact correct _ _ _

theorem Best.unique (x : Best B m n k) (y : Best B m n s) : k = s := by
  exact Nat.le_antisymm (y.bound _ x.attained) (x.bound _ y.attained)

end Pinwheel.Collective.Alignment
