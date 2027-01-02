import Pinwheel.Collective.AlternateLaw

/-! A choice of options and waivers. One pulse per option.
A second pulse per group copies z, the simultaneous release
of all returns. It can be shared on different output pins. -/
namespace Pinwheel.Collective.Alternate

open Classical Pooling Strobe
open Feedback.Drain (Fell)

variable {n k m j bus t : Nat}
variable {p : Sheet n k m → Prop} {first : Fin n → Fin k → Fin m}
variable {seed : Fin k → Prop} {b : Fin k} {i : Fin n} {a : Fin m}

abbrev Tap (k m : Nat) := Fin k × Option (Fin m)

def outward (first : Fin n → Fin k → Fin m) (p : Sheet n k m → Prop) :
    Layer (Tap k m) (Fin k) where
  gate j
    | (_,none) => True
    | (b,some a) => ∃ lt : j < n,
        Read (Options.send first) p (⟨j,lt⟩,b,a) (height first (⟨j,lt⟩,b,a))
  edge u _ := u.2 = none

def inward (first : Fin n → Fin k → Fin m) (p : Sheet n k m → Prop) :
    Layer (Fin k) (Tap k m) where
  gate j b := ∃ lt : j < n, Read (Options.send first) p (⟨j,lt⟩,b,first ⟨j,lt⟩ b) 1
  edge b u := u.1 = b

def state (first : Fin n → Fin k → Fin m) (p : Sheet n k m → Prop)
    (seed : Fin k → Prop) : Nat → Fin k → Prop
  | 0 => seed
  | j+1 => (inward first p).fire j ((outward first p).fire j (state first p seed j))

def pulse (first : Fin n → Fin k → Fin m) (p : Sheet n k m → Prop)
    (seed : Fin k → Prop) (j : Nat) :=
  (outward first p).fire j (state first p seed j)

def latched (first : Fin n → Fin k → Fin m) (p : Sheet n k m → Prop)
    (seed : Fin k → Prop) (j : Nat) := ¬∃ b, state first p seed j b

theorem echo : pulse first p seed j (b,none) ↔ latched first p seed j := by
  simp [pulse,Layer.fire,free,outward,latched]

theorem grant : pulse first p seed i.val (b,some a) ↔
    Read (Options.send first) p (i,b,a) (height first (i,b,a)) := by
  simp [pulse,Layer.fire,free,outward,i.isLt]

theorem skip : ¬pulse first p seed n (b,some a) := by
  simp [pulse,Layer.fire,outward]

theorem blocked :
    (∃ tap, (inward first p).edge b tap ∧ pulse first p seed i.val tap) ↔
      latched first p seed i.val ∨
      ∃ a, Read (Options.send first) p (i,b,a) (height first (i,b,a)) := by
  constructor
  · rintro ⟨⟨c,_|a⟩,eq,on⟩
    · exact Or.inl (echo.mp on)
    change c = b at eq
    subst c
    exact Or.inr ⟨a,grant.mp on⟩
  rintro (on|⟨a,on⟩)
  · exact ⟨(b,none),rfl,echo.mpr on⟩
  exact ⟨(b,some a),rfl,grant.mpr on⟩

theorem returns :
    state first p seed (i.val+1) b ↔
      Options.returnLow first p (latched first p seed i.val) i b := by
  change (inward first p).fire i.val (pulse first p seed i.val) b ↔ _
  rw [Layer.fire,free,blocked]
  simp [Options.returnLow,inward,i.isLt]

theorem loop (start : ∃ b, seed b) : Options.Run first p (latched first p seed) := by
  constructor
  · exact fun impossible => impossible start
  intro i
  simp only [latched,Options.next,returns]

end Pinwheel.Collective.Alternate
