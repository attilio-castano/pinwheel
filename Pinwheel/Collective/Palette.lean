import Pinwheel.Collective.Charges

/-! Request one extra match from any subset of starting states.
Each word restores the five states, including the delayed releases.
Use the two alphabets in sequence for arbitrary bounded costs. -/
namespace Pinwheel.Collective.Feedback.Palette

open Rate Index Weight

def patterns (s : Bool) : Array Nat :=
  if s then #[
    0xc000011e00fe237, 0xc00008c703c47b7, 0x381b1f88d8f, 0xe0698fc0118f,
    0x447d31e23f, 0x88dc531c0c06037, 0x11bc0e0698c001f, 0x1100446fa62008f,
    0x11c4711b1c46037, 0x81c470231c46037, 0xe0698c07c46f, 0xc08e22237006037,
    0xa6204637118003f, 0xc0180d8e06c408f, 0x70301e0711c0f, 0xc0180d8e044446f,
    0xc46c781c0000d8f, 0xc000463c0e0698f, 0x1c08f81c0d8f, 0xf4c40118d310047,
    0x60301fc46e047, 0x8888d8e23003c0f, 0x38180d8c07e047, 0xe06036380222237,
    0x4c408c6e230007f, 0xe04634c60301c0f, 0x1c0d8d3111bf, 0xe2301c01111118f,
    0x4c40023c44088df, 0x60363811111bf, 0x80301b1c08888df, 0x1102222231b1c0f]
  else #[
    0x1c4401110231ff, 0x180381a698e06f, 0x1007034d31c0df, 0x60301bc46c7f,
    0xe069a6381bf, 0x11c0f0381bf, 0x1110231e008f6f, 0x2388e230180ff,
    0xd31e9a63c0f, 0x10301b1c46037f, 0x180d8f03edf, 0x1e001b1c01e047,
    0x220463c011edf, 0x1b7a63c4400047, 0x188d8de230180f, 0x234c6c6f80047,
    0x14c698f0301bb7, 0x1f6f8180d8f, 0x1e2301b8180d8f, 0x7c0e98fb7,
    0x14c698d31801bf, 0x98f0388c001bf, 0x1c0f11b8006037, 0x1c4698f00003b7,
    0x1c0df811c0f, 0x74c7db81f, 0x14c780388c00df, 0x11c4698d8df,
    0x10074c7db8000f, 0x76fc4698f, 0x111a63c0000edf, 0x11c46e2388f]

def size (s : Bool) : Nat := if s then 60 else 53

def fee (s t : Bool) : Nat :=
  if s then (if t then 18 else 35) else (if t then 16 else 30)

def index (u : Digit → Bool) :=
  (u 0).toNat+2*(u 1).toNat+4*(u 2).toNat+8*(u 3).toNat+16*(u 4).toNat

def word (s : Bool) (u : Digit → Bool) :=
  digits (size s) ((patterns s)[index u]?.getD 0)

def bit (s : Bool) (u : Digit → Bool) : Fee :=
  ⟨fun t q => ((t == s) && u q).toNat⟩

def Good (s : Bool) (u : Digit → Bool) :=
  ∀ q : Digit, arrive (word s u) q.val = q.val ∧
    ∀ t, bill t q.val (word s u) = fee s t + ((t == s) && u q).toNat

def flags (a b c d e : Bool) (q : Digit) :=
  match q.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

theorem table : ∀ s a b c d e, Good s (flags a b c d e) := by
  unfold Good
  decide +kernel

theorem checked (s : Bool) (u : Digit → Bool) : Good s u := by
  have eq : u = flags (u 0) (u 1) (u 2) (u 3) (u 4) := by
    funext q
    have split : ∀ i : Digit, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    rcases split q with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [eq]
  exact table _ _ _ _ _ _

theorem programmable (s : Bool) (u : Digit → Bool) :
    Pays (word s u) id (bit s u) (fun t => fee s t) := by
  intro q
  obtain ⟨same, due⟩ := checked s u q
  have lt : q.val < 36 := by omega
  constructor
  · rw [id, ← represented, ← (advance _ lt).2, same]
  intro t
  rw [← represented, ← counted lt, due, Int.natCast_add]
  rfl

end Pinwheel.Collective.Feedback.Palette
