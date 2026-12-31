import Pinwheel.Collective.MirrorSample

/-! Timed vetoes have a single interval of low levels, including
one extra tick at the trailing boundary. No transmitted data. -/
namespace Pinwheel.Collective.Mirror

open Classical Program.StreamingReady Pipeline Skew Ordinal Allocation
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Allocation.Stream}
variable {v : Fin 3} {lag : Lag} {x y : Line}

def shade : Pins := {enabled := 7}
def long : Cell := {lowDuration := 3, highDuration := 6, lowPins := shade, highPins := shade}
def short : Cell := {highDuration := 1, lowPins := shade, highPins := shade}

def Solid (cell : Cell) (q : Nat) :=
  0 < q ∧ cell.lowPins = shade ∧ Alternate.Pattern cell q (fun _ => shade)

def Blocked (x : Line) (f e : Nat) :=
  ∃ lag : Lag, ∀ i, x i ↔ lag.tick i < f ∨ e < lag.tick i

variable {cell : Cell}

theorem long_solid : Solid long 12 := by
  exact ⟨by decide,rfl,rfl,rfl,rfl,by decide,by decide +kernel⟩

theorem short_solid : Solid short 4 := by
  exact ⟨by decide,rfl,rfl,rfl,rfl,by decide,by decide +kernel⟩

theorem steady (first : (h.state f).pins = shade)
    (run : ∀ j, j ≤ n → Alternate.Trace h (f+q*j) q (fun _ => shade))
    (lo : f ≤ i) (hi : i ≤ f+q*(n+1)) : (h.state i).pins = shade := by
  induction n
  · rw [Nat.mul_one] at hi
    rcases Nat.eq_or_lt_of_le lo with rfl|lt
    · exact first
    have eq := run 0 (Nat.zero_le _) (i-f) (by omega) (by omega)
    rwa [show f+q*0+(i-f) = i by omega] at eq
  rename_i n ih
  by_cases old : i ≤ f+q*(n+1)
  · exact ih (fun j le => run j (by omega)) old
  rw [Nat.mul_succ] at hi
  have eq := run (n+1) (Nat.le_refl _) (i-(f+q*(n+1))) (by omega) (by omega)
  rwa [show f+q*(n+1)+(i-(f+q*(n+1))) = i by omega] at eq

theorem Solid.line (code : Solid cell q) (go : Alternate.Timed h cell f n)
    (v : Fin 3) (lag : Lag) : Blocked (quietPin h v lag) f (f+q*(n+1)) := by
  obtain ⟨before,first,wave,_,after⟩ := go.completed code.2.2
  rw [code.2.1] at first
  refine ⟨lag,fun i => ?_⟩
  by_cases a : lag.tick i < f
  · simp [quietPin,Lag.sees,output,before _ a,a]
  by_cases b : f+q*(n+1) < lag.tick i
  · simp [quietPin,Lag.sees,output,after _ b,b]
  have on : ∀ k : Fin 3, shade.enabled[k.val]'k.isLt = true := by decide +kernel
  have e := steady first wave (i := lag.tick i) (by omega) (by omega)
  simp [quietPin,Lag.sees,output,e,on,a,b]

theorem Blocked.long (bar : Blocked x f e)
    (lo : f+2 = t+12*a) (hi : e+2 = t+12*w) :
    Level x t (fun j => j < a ∨ w ≤ j) := by
  obtain ⟨lag,wave⟩ := bar
  intro j i l r
  rw [wave]
  have := lag.now i
  have := lag.prior i
  omega

theorem Blocked.short (bar : Blocked x f e)
    (lo : f+2 = t+4*a) (hi : e+2 = t+4*w) (j : Nat) :
    Aperture x (t+4*j) (j < a ∨ w ≤ j) := by
  obtain ⟨lag,wave⟩ := bar
  constructor
  · intro free
    rw [wave]
    have := lag.now (t+4*j+1)
    have := lag.prior (t+4*j+1)
    omega
  intro closed i l r
  rw [wave]
  have := lag.now i
  have := lag.prior i
  omega

theorem Blocked.blank (bar : Blocked x f e) (old : e+2 ≤ t)
    (after : t ≤ i) : x i := by
  obtain ⟨lag,wave⟩ := bar
  exact (wave i).mpr (Or.inr (by have := lag.prior i; omega))

end Pinwheel.Collective.Mirror
