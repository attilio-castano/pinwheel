import Pinwheel.Collective.SingleBusStorage

/-! Realize every displacement on the board. This turns the row lower
bound into a sharp minimum for fixed two-level table programs with
independent bits. Only the marker-to-reader path gets the extra tick. -/
namespace Pinwheel.Collective.SingleBus

namespace Storage

def radius (extra : Bool) := if extra then 13 else 12

def admissible (extra : Bool) (b : Board) := extra = true ∨ b.good

def testLag (z : Nat) (i j : Port) :=
  if i = 4 ∧ j = 6 then z-10 else min 2 (10-z-2*(if i = 5 then 4 else i.val))

variable (q : Pitch) (extra : Bool)

theorem possible (z : Nat) :
    (∃ b, admissible extra b ∧ b.drift = z) ↔ z ≤ radius extra := by
  constructor
  · rintro ⟨b,ok,rfl⟩
    rcases ok with e|ok
    · subst extra; exact b.phase.1
    have := b.ordinary ok
    unfold radius
    split <;> omega
  intro hz
  have le : z < 14 := by unfold radius at hz; split at hz <;> omega
  let b : Board := ⟨testLag z,by
    intro i j
    unfold testLag
    split <;> omega⟩
  refine ⟨b,?_,?_⟩
  · by_cases e : extra = true
    · exact Or.inl e
    rw [radius,if_neg e] at hz
    right
    change z-10 ≤ 2
    omega
  have fill : ∀ u : Fin 14, 10 + testLag u 4 6 - (testLag u 0 1 + testLag u 1 2 +
      testLag u 2 3 + testLag u 3 5 + testLag u 5 6) = u.val := by decide +kernel
  exact fill ⟨z,le⟩

def Implements (p : Address → Nat) (extra : Bool) (code : Nat → Option (Fin k)) :=
  ∀ f : Table, ∃ word : Fin k → Bool, ∀ x b, admissible extra b →
    ((code (p x + b.drift)).map word).getD true = f x

theorem translate (p : Address → Nat) (site : Nat → Option (Fin k)) :
    Implements p extra site ↔ CanStore p (radius extra) site := by
  constructor
  · intro ok f
    obtain ⟨w,v⟩ := ok f
    refine ⟨w,?_⟩
    intro x z hz
    obtain ⟨b,ok,rfl⟩ := (possible extra z).mpr hz
    exact v x b ok
  intro ok f
  obtain ⟨w,v⟩ := ok f
  exact ⟨w,fun x b u => v x b.drift ((possible extra _).mp ⟨b,u,rfl⟩)⟩

theorem inRange (t : Nat) (lt : t < q.size) : physical t q < 64 := by
  unfold physical
  split <;> cases q <;> simp only [Pitch.size,Pitch.width] at * <;> omega

def site (t : Nat) : Option Address :=
  if lt : t < q.size then some ⟨physical t q, inRange q t lt⟩ else none

theorem atSite {t : Nat} {i : Address} (h : site q t = some i) : physical t q = i.val := by
  unfold site at h
  split at h
  · exact congrArg Fin.val (Option.some.inj h)
  contradiction

theorem first (i : Fin 32) (t : Nat) (e : site q t = some (slotA i)) :
    (q.width*i.val ≤ t ∧ t < q.width*i.val + q.first) ∨
    t = q.width*i.val + q.first + (q.width-q.first-1) := by
  have eq : physical t q = 2*i.val := atSite q e
  unfold physical at eq
  split at eq <;> cases q <;> simp only [Pitch.first,Pitch.width] at * <;> omega

theorem second (i : Fin 32) (t : Nat) (e : site q t = some (slotB i)) :
    q.width*i.val + q.first ≤ t ∧ t < q.width*i.val + q.first + (q.width-q.first-1) := by
  have eq : physical t q = 2*i.val+1 := atSite q e
  unfold physical at eq
  split at eq <;> cases q <;> simp only [Pitch.first,Pitch.width] at * <;> omega

def actual : Layout 32 where
  start i := q.width*i.val
  low _ := q.first
  high _ := q.width-q.first-1
  site := site q
  first := first q
  second := second q

def base (x : Address) := q.pos (slot x)

theorem cost : (actual q).total = q.size := by
  cases q <;> decide +kernel

theorem installed (f : Table) (x : Address) (b : Board) :
    (((actual q).site (base q x + b.drift)).map (fun i => f (owner i.val))).getD true =
    cell f (readOffset x b q) q := by
  rw [base,← offset x b q]
  change ((site q (readOffset x b q)).map _).getD true = _
  rw [site,dif_pos (address_range x b q)]
  rfl

theorem enough (ok : extra = true → q = .spare) :
    Implements (base q) extra (actual q).site := by
  intro f
  refine ⟨fun i => f (owner i.val),?_⟩
  intro x b allowed
  rw [installed]
  rcases allowed with e|good
  · rw [ok e,selected _ _ _ .spare]; simp [boardBit,Pitch.slip]
  exact valid x b f good q

theorem rows (p : Address → Nat) (l : Layout k) (ok : Implements p extra l.site) :
    32 ≤ k := by
  have bits := ((translate extra _ _).mp ok).bits
  omega

theorem required (p : Address → Nat) (l : Layout 32) (ok : Implements p extra l.site) :
    (if extra then 928 else 864) ≤ l.total := by
  have h := total (l:=l) ((translate extra p l.site).mp ok) (by cases extra <;> decide)
  cases extra <;> exact h

theorem frontier :
    (∃ p, Implements p extra (actual q).site) ↔ (extra = true → q = .spare) := by
  constructor
  · rintro ⟨p,ok⟩ rfl
    have h := required true p (actual q) ok
    rw [cost] at h
    cases q <;> simp [Pitch.size,Pitch.width] at h ⊢
  exact fun ok => ⟨base q,enough q extra ok⟩

theorem minimum :
    let q₀ := if extra then Pitch.spare else Pitch.tight
    Implements (base q₀) extra (actual q₀).site ∧
    (actual q₀).total = (if extra then 928 else 864) ∧
    ∀ (p : Address → Nat) (l : Layout 32), Implements p extra l.site → (actual q₀).total ≤ l.total := by
  intro q₀
  have time : (actual q₀).total = (if extra then 928 else 864) := by
    rw [cost]
    unfold q₀
    cases extra <;> rfl
  refine ⟨enough q₀ extra ?_, time, ?_⟩
  · rintro rfl; rfl
  rw [time]
  exact required extra

end Storage

end Pinwheel.Collective.SingleBus
