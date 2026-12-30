import Pinwheel.Collective.AlternateWave

/-! The boundary is already driven by the low mask. A two-low,
one-high duration therefore gives a single release at offset
three, repeated every four clocks. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe

variable {bus t n j i f k d : Nat} {c : Cell} {p : Program} {h : Execution bus p}

open Feedback.Drain (Fell)
open Comparison

def clamp : Cell := {lowDuration := 1, lowPins := {enabled := 7}}

structure Clamp (h : Execution bus p) (t n : Nat) : Prop where
  audit : Nonempty (Ledger h)
  cmd : ∃ f, f+2 = t ∧ Issue h clamp f (n+1) ∧ ∀ i, i ≤ f → (h.state i).pins = {}
  last : Alignment.Final h t

def Period (h : Execution bus p) (t : Nat) :=
  ∀ d, 0 < d → d ≤ 4 → (h.state (t+d)).pins = if d = 3 then {} else clamp.lowPins

theorem Clamp.step (l : Ledger h) (go : Span.Ready (h.state t) clamp (k+1) 0) :
    Period h t ∧ Span.Next (h.state (t+4)) clamp k 0 := by
  have can : (h.state t).canReserve := by
    simp [State.canReserve,State.rxReady,State.txReady,go.2.2.1,Instruction.cell,clamp]
  obtain ⟨out,next,_⟩ := Span.cell l go can (bit := false) rfl
  refine ⟨?_,next⟩
  intro d lo hi
  let a : Fin 4 := ⟨d-1,by omega⟩
  have pattern : ∀ b, ∀ i : Fin 4, (Span.pins clamp b false)[i.val]'i.isLt =
      if i.val = 2 then {} else clamp.lowPins := by decide +kernel
  have pins := (out.get _ a.isLt).trans (pattern _ a)
  rw [show t+1+a.val = t+d by dsimp [a]; omega] at pins
  simpa only [show a.val = 2 ↔ d = 3 by dsimp [a]; omega] using pins

theorem Clamp.chain (l : Ledger h) (go : Span.Next (h.state t) clamp k 0) :
    (∀ j, j < k → Period h (t+4*j)) ∧ Fetch (h.state (t+4*k)) 1 := by
  induction k generalizing t
  · exact ⟨fun _ lt => by omega,go⟩
  rename_i k ih
  obtain ⟨pulse,next⟩ := step l (show Span.Ready (h.state t) clamp (k+1) 0 from go)
  obtain ⟨tail,halt⟩ := ih next
  refine ⟨?_,by rwa [show t+4*(k+1) = t+4+4*k by omega]⟩
  rintro (_|j) lt
  · exact pulse
  rw [show t+4*(j+1) = t+4+4*j by omega]
  exact tail j (by omega)

theorem Clamp.wave (go : Clamp h t n) :
    (∀ i, i < t → (h.state i).pins = {}) ∧ (h.state t).pins = clamp.lowPins ∧
    (∀ j, j ≤ n → Period h (t+4*j)) ∧ Fell h (t+4*(n+1)) := by
  obtain ⟨f,rfl,start,quiet⟩ := go.cmd
  obtain ⟨phase,pc,left⟩ := start.fetch
  obtain ⟨ready,pins⟩ := Span.prime (h := h) (row := 0)
    ⟨phase,pc⟩ start.word left start.pos (b := f+2) (fun _ lo hi => by omega)
    (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨l⟩ := go.audit
  have first : Span.Next (h.state (f+2)) clamp (n+1) 0 := by
    rw [Span.Next,if_neg (by omega)]; exact ready
  obtain ⟨out,halt⟩ := chain l first
  refine ⟨?_,?_,fun j le => out j (Nat.lt_succ_of_le le),?_⟩
  · intro i lt
    by_cases before : i ≤ f
    · exact quiet i before
    rw [show i = f+1 by omega,h.transition]
    simp [Program.StreamingReady.step,(h.runtime f).1,start.cmd,start.ok,State.start,go.last.openPin]
  · rw [pins]; cases decide (n+1 = 1) <;> rfl
  exact ⟨by simp [halt.1,Phase.busy],(halts (h := h) (t := f+2+4*(n+1)) halt go.last.last).2⟩

theorem Clamp.before (go : Clamp h t n) (lt : i < t) (v : Fin 3) : high h i v := by
  rw [high,go.wave.1 i lt]
  simp

theorem Clamp.shut (go : Clamp h t n) (lo : t ≤ i) (hi : i < t+3) (v : Fin 3) :
    ¬high h i v := by
  have eq : (h.state i).pins = clamp.lowPins := by
    rcases Nat.eq_or_lt_of_le lo with eq|gt
    · exact eq ▸ go.wave.2.1
    have atD := go.wave.2.2.1 0 (Nat.zero_le n) (i-t) (by omega) (by omega)
    rwa [if_neg (by omega),show t+4*0+(i-t) = i by omega] at atD
  rw [high,eq]
  have : ∀ v : Fin 3, clamp.lowPins.enabled[v.val]'v.isLt ≠ false := by decide +kernel
  exact this v

theorem Clamp.pass (go : Clamp h t n) (le : j ≤ n) (v : Fin 3) :
    high h (t+3+4*j) v := by
  have atD := go.wave.2.2.1 j le 3 (by decide) (by decide)
  rw [high,show t+3+4*j = t+4*j+3 by omega,atD,if_pos rfl]
  simp

end Pinwheel.Collective.Alternate
