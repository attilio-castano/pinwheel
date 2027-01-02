import Pinwheel.Collective.ChoiceDelta

/-! A merge makes at least one starting state disappear from one
branch. A common suffix can then alter the total in just one branch.
Use this to price either kind of merge without a restriction. -/
namespace Pinwheel.Collective.Feedback

open Index Transform Fee

namespace Fee

variable (x y : Fee) (s : Bool)

@[simp] theorem sum_zero : (0 : Fee).sum s = 0 := rfl

@[simp] theorem sum_add : (x+y).sum s = x.sum s + y.sum s := by
  simp only [sum, add_at]
  omega

@[simp] theorem sum_sub : (x-y).sum s = x.sum s - y.sum s := by
  simp only [sum, sub_at]
  omega

theorem sum_repeat (f : Op) (n : Nat) :
    ((many n x).via f).sum s = (n : Int)*(x.via f).sum s := by
  simp [sum, Int.mul_add]

end Fee

namespace Choice

variable (book : Index.Complete 24)
variable {f g : Op} {x y a b : Fee}

def Loose (f g : Op) := ∀ a b, Offers f g a b

include book in
theorem adjust (raw : Offers f g x y)
    (fits : b.sum true - a.sum true ≤ y.sum true - x.sum true) : Offers f g a b := by
  have le : (b-y-(a-x)).sum true ≤ 0 := by
    simp only [Fee.sum_sub]
    omega
  have first := selectable book _ le
  have pair := (Palette.common (a-x)).pair first
  apply pair.annotate raw <;> intro s q <;> simp <;> omega

include book in
theorem loose (raw : Offers f g x y) (t : Fee)
    (more : (t.via g).sum true - (t.via f).sum true = 1) : Loose f g := by
  intro a b
  let n := (b.sum true - a.sum true - (y.sum true - x.sum true)).toNat
  have change := raw.seq (Palette.common (many n t))
  apply adjust book change
  simp only [Fee.sum_add, Fee.sum_repeat]
  have eq : (t.via g).sum true = 1 + (t.via f).sum true := by omega
  rw [eq, Int.mul_add, Int.mul_one]
  unfold n
  omega

theorem miss :
    ∀ i j : Digit, i ≠ j →
      ((basis true i).via id).sum true - ((basis true i).via (collapse i j)).sum true = 1 ∧
      ((-(basis true i)).via (collapse i j)).sum true - ((-(basis true i)).via id).sum true = 1 := by
  decide +kernel

include book in
theorem three :
    Offers id (exchange 0 1) 0 0 ∧ Loose (collapse 0 1) id ∧ Loose id (collapse 0 1) := by
  obtain ⟨_,_,_,⟨swap,price⟩,left,right⟩ := verified
  refine ⟨adjust book (Words.make swap price) ?_, ?_, ?_⟩
  · decide +kernel
  · exact loose book (Words.write left) (basis true 0) (miss 0 1 (by decide)).1
  exact loose book (Words.write right) (-(basis true 0)) (miss 0 1 (by decide)).2

def Independent (f : Op) := Offers f id 0 0 ∧ Offers id f 0 0

include book in
theorem reverseSwap : Independent (exchange 0 1) := by
  have ok := (three book).1
  refine ⟨?_,ok⟩
  have more := ok.plain (shared book (exchange 0 1))
  have eq : exchange (0 : Digit) 1 ∘ exchange 0 1 = id := funext (inverse 0 1)
  rw [eq] at more
  exact more

include book in
theorem relabel (h : Independent f) (a b : Digit) (ne : a ≠ b) :
    Independent (fromPair a b ∘ f ∘ toPair a b) := by
  have eq : fromPair a b ∘ id ∘ toPair a b = id := funext (positions a b ne).1
  have low := ((shared book (toPair a b)).plain h.1).plain (shared book (fromPair a b))
  have high := ((shared book (toPair a b)).plain h.2).plain (shared book (fromPair a b))
  rw [eq] at low high
  exact ⟨low, high⟩

theorem atPair : ∀ i j : Digit, i ≠ j → ∀ q : Digit,
    (fromPair i j ∘ exchange 0 1 ∘ toPair i j) q = exchange i j q ∧
    (fromPair i j ∘ collapse 0 1 ∘ toPair i j) q = collapse i j q := by
  decide +kernel

include book in
theorem independent_pair (i j : Digit) :
    Independent (exchange i j) ∧ Independent (collapse i j) := by
  by_cases same : i = j
  · subst j
    have e : exchange i i = id := by funext q; simp [exchange]; grind
    have c : collapse i i = id := by funext q; simp [collapse]; grind
    rw [e,c]
    exact ⟨⟨Offers.empty, Offers.empty⟩, ⟨Offers.empty, Offers.empty⟩⟩
  have act := atPair i j same
  rw [← funext fun q => (act q).1, ← funext fun q => (act q).2]
  exact ⟨relabel book (reverseSwap book) i j same,
    relabel book ⟨(three book).2.1 0 0, (three book).2.2 0 0⟩ i j same⟩

theorem closed : Closed (fun _ f => Independent f) := by
  refine ⟨⟨Offers.empty, Offers.empty⟩, ?_, fun value _ => value⟩
  intro _ _ f g a b
  exact ⟨a.1.plain b.1, a.2.plain b.2⟩

include book in
theorem independent (f : Op) : Independent f := by
  obtain ⟨g,h,eq,_⟩ := closed.assign (k := 0)
    (fun i j => (independent_pair book i j).1)
    (fun i j => (independent_pair book i j).2) f (List.finRange 5)
  have same : g = f := funext fun x => eq x (List.mem_finRange x)
  exact same ▸ h

include book in
theorem plain (f g : Op) : Offers f g 0 0 := by
  exact (independent book f).1.plain (independent book g).2

include book in
theorem erased (i j : Digit) (diff : i ≠ j) :
    Loose (collapse i j) id ∧ Loose id (collapse i j) := by
  obtain ⟨a,b⟩ := miss i j diff
  exact ⟨loose book (plain book (collapse i j) id) (basis true i) a,
    loose book (plain book id (collapse i j)) (-(basis true i)) b⟩

theorem collision (h : ¬Function.Injective f) :
    ∃ i j, i ≠ j ∧ f ∘ collapse i j = f := by
  have some : ∃ i j, i ≠ j ∧ f i = f j := by
    apply Classical.byContradiction
    intro none
    exact h fun {i j} eq => Classical.byContradiction fun ne => none ⟨i,j,ne,eq⟩
  obtain ⟨i,j,diff,eq⟩ := some
  exact ⟨i,j,diff,by funext q; simp only [Function.comp_apply, collapse]; split <;> grind⟩

theorem Loose.then (h : Loose f g) {i j : Op} (t : Offers i j 0 0) :
    Loose (i ∘ f) (j ∘ g) := by
  intro a b
  have p := (h a b).seq t
  have eq (d : Fee) (f : Op) : d + (0 : Fee).via f = d := by ext s q; simp
  rw [eq,eq] at p
  exact p

include book in
theorem sufficient (fits : Function.Injective f → Function.Injective g → y.sum true ≤ x.sum true) :
    Offers f g x y := by
  by_cases lo : Function.Injective f
  · by_cases hi : Function.Injective g
    · apply adjust book (plain book f g)
      simp only [sum_zero]
      have := fits lo hi
      omega
    obtain ⟨i,j,ne,eq⟩ := collision hi
    have any := ((erased book i j ne).2.then (plain book f g)) x y
    rw [eq] at any
    exact any
  obtain ⟨i,j,ne,eq⟩ := collision lo
  have any := ((erased book i j ne).1.then (plain book f g)) x y
  rw [eq] at any
  exact any

end Pinwheel.Collective.Feedback.Choice
