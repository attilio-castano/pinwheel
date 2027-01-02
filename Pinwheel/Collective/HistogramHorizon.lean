import Pinwheel.Collective.HistogramAlphabet

/-! Pack two observations subject to independent integer delays.
The observed quantities may be the two times or the successive intervals.
The exact horizon bound is identical for these two error models. -/
namespace Pinwheel.Collective.Histogram

open Query Crossing

variable {A B : Type} {s : A → Prop} {r : B → Prop} {g m n u w d : Nat}
variable {x y i j t b : Nat} {intervals : Bool}

def FitsTime (intervals : Bool) (t b x y : Nat) :=
  if intervals then x+b+(y+b) ≤ t else x+b ≤ y ∧ y+b ≤ t

def Reports (intervals : Bool) (t b g : Nat) :=
  ∃ read : Nat → Nat → Four, ∀ v, valid v g →
    ∃ x y, FitsTime intervals t b x y ∧ ∀ i j, x ≤ i → i < x+b → y ≤ j → j < y+b →
      read i j = v

def number (intervals : Bool) (x y : Nat) := (x,if intervals then x+1+y else y)
def second (intervals : Bool) (p : Nat × Nat) := if intervals then p.2-(p.1+1) else p.2

def top (b x : Nat) := (x+1)*b-1

theorem upperMember (pos : 0 < b) (x : Nat) :
    x ≤ top b (x/b) ∧ top b (x/b) < x+b := by
  have lo := Nat.div_mul_le_self x b
  have hi := Nat.lt_mul_div_succ x pos
  rw [Nat.mul_comm,Nat.succ_mul] at hi
  rw [top,Nat.succ_mul]
  omega

theorem block (pos : 0 < b) (lo : x*b ≤ i) (hi : i < x*b+b) : i/b = x := by
  have := (Nat.le_div_iff_mul_le pos).mpr lo
  rw [← Nat.succ_mul,← Nat.div_lt_iff_lt_mul pos] at hi
  omega

theorem FitsTime.pack (pos : 0 < b) (fit : FitsTime intervals t b x y) :
    chain (t/b) (number intervals (x/b) (y/b)) := by
  have lo := Nat.div_mul_le_self x b
  have hi := Nat.div_mul_le_self y b
  cases intervals <;> simp only [FitsTime,chain,number,Bool.false_eq_true,ite_false,ite_true] at fit ⊢
  · rw [Nat.lt_div_iff_mul_lt pos,Nat.lt_div_iff_mul_lt pos]
    omega
  rw [Nat.lt_div_iff_mul_lt pos,Nat.add_mul,Nat.succ_mul]
  constructor
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  omega

theorem fitPair {p : Nat × Nat} (pos : 0 < b) (inside : chain (t/b) p) (intervals : Bool) :
    FitsTime intervals t b (p.1*b) (second intervals p*b) ∧
    number intervals p.1 (second intervals p) = p := by
  obtain ⟨ord,lt⟩ := inside
  rw [Nat.lt_div_iff_mul_lt pos] at lt
  have earlier := Nat.mul_le_mul_right b ord
  rw [Nat.succ_mul] at earlier
  cases intervals <;> simp [FitsTime,number,second]
  · omega
  rw [Nat.sub_mul,Nat.succ_mul]
  rw [Nat.add_sub_of_le ord]
  exact ⟨by omega,rfl⟩

theorem channel (pos : 0 < b) :
    Reports intervals t b g ↔ triples (g+3) ≤ pairs (t/b) := by
  rw [← alphabet (chainCount _)]
  constructor
  · rintro ⟨read,code⟩
    refine ⟨fun p => read (top b p.1) (top b (second intervals p)),?_⟩
    intro v valid
    obtain ⟨x,y,fit,dec⟩ := code _ valid
    have endAt : second intervals (number intervals (x/b) (y/b)) = y/b := by
      cases intervals <;> simp [second,number]
    refine ⟨_,fit.pack pos,?_⟩
    dsimp only
    rw [endAt]
    exact dec _ _ (upperMember pos x).1 (upperMember pos x).2
      (upperMember pos y).1 (upperMember pos y).2
  rintro ⟨read,code⟩
  refine ⟨fun i j => read (number intervals (i/b) (j/b)),?_⟩
  intro v valid
  obtain ⟨p,inside,eq⟩ := code _ valid
  obtain ⟨room,undo⟩ := fitPair pos inside intervals
  refine ⟨_,_,room,?_⟩
  intro i j a c d e
  dsimp only
  rw [block pos a c,block pos d e,undo,eq]

theorem horizon (pos : 0 < b) :
    Reports intervals t b g ↔ (g+1)*(g+2)*(g+3) ≤ 3*(t/b)*(t/b-1) := by
  have room (k : Nat) : 3*k*(k-1) = 6*pairs k := by
    cases k
    · rfl
    rename_i n
    rw [Nat.succ_sub_one]
    have := twice n
    grind
  rw [room,← six,channel pos]
  omega

theorem examples (intervals : Bool) :
    Recovers (fun _ : Fin 65536 × Fin 65536 => True) 2951 ∧
    ¬ Recovers (fun _ : Fin 65536 × Fin 65536 => True) 2952 ∧
    Reports intervals 204552 4 1985 ∧ ¬ Reports intervals 204551 4 1985 := by
  rw [plain,plain,horizon (by decide),horizon (by decide)]
  decide +kernel

end Pinwheel.Collective.Histogram
