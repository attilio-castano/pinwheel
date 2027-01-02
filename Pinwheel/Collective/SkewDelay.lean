import Pinwheel.Collective.SkewLaw

/-! Give each path its own choice of current or previous sample.
A pulse covering four positions has a three-position interval
where its value is independent of every such choice. -/
namespace Pinwheel.Collective.Skew

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i d q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}
variable {A B : Type} {left : A → Chip bus} {right : B → Chip bus}
variable {x : A → Nat} {y : B → Nat}
open Alternate (Layer balance spent after Path)
variable {L : Layer A B} {R : Layer B A}
variable {z : B → Prop} {w : A → Prop}
variable {u : Nat → A → Prop} {v : Nat → B → Prop}

abbrev Line := Nat → Prop

structure Lag where
  tick : Nat → Nat
  now : ∀ i, tick i ≤ i
  prior : ∀ i, i ≤ tick i + 1

def Lag.sees (d : Lag) (x : Line) : Line := fun i => x (d.tick i)

def quiet (x : Line) (f t : Nat) := ∀ i, f ≤ i → i < t → ¬x i

structure Aperture (x : Line) (t : Nat) (b : Prop) : Prop where
  core : b → x (t+1)
  block : ¬b → quiet x t (t+3)

def output (h : Execution bus p) (pin : Fin 3) : Line :=
  fun i => (h.state i).pins.enabled[pin.val] = true

def taps (right : B → Chip bus) (pin : B → Fin 3) (lag : A → B → Lag) (a : A) (i : Nat) :=
  fun b => (lag a b).sees (output (right b).run (pin b)) i

variable {pin : B → Fin 3} {lag : A → B → Lag} {a : A}

theorem Lag.interval (d : Lag) (lo : t ≤ i) (hi : i < t+3) :
    t ≤ d.tick i + 1 ∧ d.tick i ≤ t+2 := by
  have := d.now i
  have := d.prior i
  omega

theorem Shows.read (w : Shows h t b) (v : Fin 3) (d : Lag) (lo : t ≤ i) (hi : i < t+3) :
    d.sees (output h v) i ↔ b := by
  obtain ⟨a,z⟩ := d.interval lo hi
  have pins := w _ a z
  unfold Alternate.driven at pins
  rw [Lag.sees,output,pins]
  have all : ∀ v : Fin 3, veto.pulse.enabled[v.val]'v.isLt = true := by decide +kernel
  split <;> simp_all

theorem Show.eq (w : Show right t z) (lo : t ≤ i) (hi : i < t+3) :
    taps right pin lag a i = z := by
  exact funext (fun b => propext ((w b).read _ _ lo hi))

theorem Free.clear (w : Free h t) (v : Fin 3) (d : Lag) : ¬d.sees (output h v) (t+1) := by
  have lo := d.prior (t+1)
  have hi := d.now (t+1)
  have pick : d.tick (t+1) = t ∨ d.tick (t+1) = t+1 := by omega
  rcases pick with eq|eq <;> simp [Lag.sees,eq,output,w.1,w.2]

theorem Released.open (w : Released right t) : Alternate.free L (taps right pin lag a (t+1)) a := by
  rintro ⟨b,_,on⟩
  exact (w b).clear (pin b) (lag a b) on

end Pinwheel.Collective.Skew
