import Pinwheel.Collective.FutureHeight

/-! Parity of the longest chain of join-irreducibles preserves every
state and simultaneously minimizes worst-case alternations below each state. -/
namespace Pinwheel.Collective.Future

open Classical Pooling
variable {A I : Type} {n k : Nat}
variable {L : Order A} {a b x y z : A} {f : A → Prop}

noncomputable def depth (L : Order A) := height L (Boundary L)
noncomputable def turns (L : Order A) (f : A → Prop) := height L (fun a b => f a ≠ f b)
def color (L : Order A) (x : A) := depth L x % 2 = 1

variable {j p : A}

theorem Boundary.step (e : Boundary L j p) :
    depth L j = depth L p + 1 := by
  have low : Walk L (Boundary L) j (depth L p + 1) :=
    ⟨j,p,L.refl _,e.lower,e.ne,e,height.attains _ _ _⟩
  refine Nat.le_antisymm ?_ low.high
  have here : Walk L (Boundary L) j (depth L j) := height.attains _ _ _
  generalize depth L j = k at here ⊢
  cases k
  · exact Nat.zero_le _
  obtain ⟨a,b,lo,lt,ne,d,tail⟩ := here
  have small : L.le b p := e.greatest _ (L.trans lt lo)
    (fun eq => ne (L.anti lt (eq.symm ▸ lo)))
  exact Nat.succ_le_succ (tail.up small).high

theorem color.separates (L : Order A) : Separates L (color L) := by
  apply Flips.separates
  intro j p e eq
  simp only [color,e.step] at eq
  have := Iff.of_eq eq
  omega

theorem Separates.lower (sep : Separates L f) (x : A) : depth L x ≤ turns L f x := by
  exact ((height.attains L (Boundary L) x).change sep.flips).high

theorem optimal (L : Order A) (x : A) : turns L (color L) x = depth L x := by
  refine Nat.le_antisymm ?_ ((color.separates L).lower x)
  apply (height.attains _ _ _).limit (depth L) (fun h => height.mono h)
  intro a b le _ ne
  have mono : depth L b ≤ depth L a := height.mono le
  exact Nat.lt_of_le_of_ne mono (fun eq => ne (congrArg (fun n => n%2 = 1) eq.symm))

theorem monotone :
    (∃ f, Separates L f ∧ ∀ a b, L.le a b → f a → f b) ↔ ∀ a, depth L a ≤ 1 := by
  constructor
  · rintro ⟨g,sep,mono⟩ a
    let value := fun x => (decide (g x)).toNat
    have h : ∀ {x y}, L.le x y → value x ≤ value y := by
      intro x y le
      have := mono x y le
      simp only [value,Bool.toNat]
      grind
    refine Nat.le_trans (sep.lower a) (Nat.le_trans ?_ (Bool.toNat_le (decide (g a))))
    apply (height.attains _ _ _).limit value h
    intro x y le _ diff
    have := mono y x le
    simp only [value,Bool.toNat]
    grind
  intro bound
  refine ⟨color L,color.separates L,?_⟩
  intro a b le
  have h : depth L a ≤ depth L b := height.mono le
  have := bound b
  unfold color
  omega

end Pinwheel.Collective.Future
