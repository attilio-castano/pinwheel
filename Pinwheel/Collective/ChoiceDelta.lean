import Pinwheel.Collective.ChoiceWords

/-! Program the difference of the two bills *before* changing
state. C is free. On E one can move a match between any two
states, or remove a match. -/
namespace Pinwheel.Collective.Feedback.Choice

open Index Transform Fee

def Delta (d : Fee) : Prop := Offers id id 0 d
def Both (d : Fee) : Prop := Delta d ∧ Delta (-d)

def toPair (i j : Digit) := exchange (exchange i 0 j) 1 ∘ exchange i 0
def fromPair (i j : Digit) := exchange i 0 ∘ exchange (exchange i 0 j) 1

variable {d r : Fee} {i j : Digit} {f g : Op}
variable (book : Index.Complete 24)


include book in
theorem shared (f : Op) : Offers f f 0 0 := by
  obtain ⟨word,_,run⟩ := book f
  apply (Palette.common (-(ofWord word))).annotate (Offers.both (Pays.measured run)) <;>
    intro s q <;> simp <;> omega

theorem positions : ∀ a b, a ≠ b →
    Function.LeftInverse (fromPair a b) (toPair a b) ∧
    toPair a b a = 0 ∧ toPair a b b = 1 := by
  unfold Function.LeftInverse
  decide +kernel

theorem Delta.add (x : Delta d) (y : Delta r) : Delta (d+r) := by
  exact Offers.pair x y

theorem Delta.many (x : Delta d) (n : Nat) : Delta (Fee.many n d) := by
  have eq : Fee.many n 0 = 0 := by ext s q; simp
  unfold Delta
  rw [← eq]
  exact Offers.repeated x n

theorem Both.sub (x : Both d) (y : Both r) : Both (d-r) := by
  have one : d-r = d + (-r) := by ext s q; simp; omega
  have two : -(d-r) = (-d) + r := by ext s q; simp; omega
  constructor
  · rw [one]
    exact x.1.add y.2
  rw [two]
  exact x.2.add y.1

include book in
theorem Delta.reindex (x : Delta d) (f g : Op) (back : Function.LeftInverse g f) :
    Delta (d.via f) := by
  have p := ((shared book f).seq x).seq (shared book g)
  have block : g ∘ id ∘ f = id := funext back
  rw [block] at p
  have h : (0 : Fee) + d.via f + (0 : Fee).via (id ∘ f) = d.via f := by
    ext s q
    simp
  rw [h] at p
  exact p

theorem indexed {a b : Digit} (to : Function.Injective f) (send : f i = a)
    (also : f j = b) : (bump a b).via f = bump i j := by
  have one (x : Digit) : f x = a ↔ x = i := by rw [← send]; exact to.eq_iff
  have two (x : Digit) : f x = b ↔ x = j := by rw [← also]; exact to.eq_iff
  ext s q
  simp [bump,basis,one,two]

include book in
theorem bump_free (different : i ≠ j) : Both (bump i j) := by
  obtain ⟨back,p,q⟩ := positions i j different
  have eq := indexed back.injective p q
  obtain ⟨h,k,_⟩ := verified
  have plus := Delta.reindex book (Words.make h.1 h.2) _ _ back
  have minus := Delta.reindex book (Words.make k.1 k.2) _ _ back
  rw [← eq]
  exact ⟨plus, minus⟩

include book in
theorem transfer (i j : Digit) : Both (basis true i - basis true j) := by
  have avail : ∀ i j : Digit, ∃ k : Digit, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k,a,b⟩ := avail i j
  have eq : basis true i - basis true j = bump k j - bump k i := by
    ext s q
    simp [bump]
    omega
  rw [eq]
  exact (bump_free book b).sub (bump_free book a)

include book in
theorem cFree (i : Digit) : Both (basis false i) := by
  obtain ⟨j,h⟩ := (show ∀ i : Digit, ∃ j : Digit, i ≠ j by decide) i
  have eq : basis false i = bump i j - (basis true i - basis true j) := by
    ext s q
    simp [bump]
  rw [eq]
  exact (bump_free book h).sub (transfer book i j)

theorem discount : Delta (-(basis true 0)) := by
  have h := verified.2.2.1
  exact Words.make h.1 h.2

def scale (z : Int) (x : Fee) : Fee := ⟨fun s q => z*x s q⟩

theorem Both.scaleBy (x : Both d) (z : Int) : Delta (scale z d) := by
  cases z
  · rename_i n
    exact x.1.many n
  rename_i n
  have eq : scale (Int.negSucc n) d = Fee.many (n+1) (-d) := by
    ext s q
    simp [scale, Int.negSucc_eq, Int.neg_mul, Int.mul_neg]
  rw [eq]
  exact x.2.many (n+1)

def column (x : Fee) (q : Digit) :=
  scale (x false q) (basis false q) + scale (x true q) (basis true q - basis true 0)

def rest (x : Fee) :=
  column x 0 + column x 1 + column x 2 + column x 3 + column x 4

theorem expand (x : Fee) (bound : x.sum true ≤ 0) :
    x = rest x + Fee.many (-x.sum true).toNat (-(basis true 0)) := by
  ext s q
  have split : ∀ i : Digit, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  simp only [Fee.sum] at bound
  cases s <;> rcases split q with rfl | rfl | rfl | rfl | rfl <;>
    simp [rest, column, scale, basis, Fee.sum] <;> omega

include book in
theorem selectable (x : Fee) (bound : x.sum true ≤ 0) : Delta x := by
  have part (q : Digit) : Delta (column x q) :=
    ((cFree book q).scaleBy _).add ((transfer book q 0).scaleBy _)
  have fixed : Delta (rest x) :=
    ((((part 0).add (part 1)).add (part 2)).add (part 3)).add (part 4)
  rw [expand x bound]
  exact fixed.add (discount.many _)

end Pinwheel.Collective.Feedback.Choice
