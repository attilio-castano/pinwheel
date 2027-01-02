import Pinwheel.Collective.SevenMask
import Pinwheel.Collective.SevenImpossible

/-! A fixed pair of active-low taps. Reorder them
according to the first stream word of the selected image. Raw
histories and network histories are both newest first. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady
open Record (Voter Net Log)
open Record.Net (Gate control bits view)

structure Port (a : Nat) (W : Type) where
  program : Program
  count : BitVec 16
  tap : Fin 2 → W

variable {a : Nat} {W : Type}
  {g h : Log W} {s r : Record.State W}

namespace Port

variable (c : Port a W)

noncomputable def data := c.tap (lane c.program)
noncomputable def aux := c.tap (flip (lane c.program))

def raw (s : Record.State W) : BitVec 2 :=
  BitVec.ofBool (!s (c.tap 1)) ++ BitVec.ofBool (!s (c.tap 0))

def look (h : Log W) : State a := ahead a c.program c.count (h.map c.raw)
def run (h : Log W) : State a := actual a c.program c.count (h.map c.raw)

def save : Gate W := fun h s => gate (c.look h) (c.raw s)

theorem once (h) : Once c.program (c.look h) := (single ..).1

theorem level (s) (k : Fin 2) :
    (c.raw s)[k.val] = !s (c.tap k) := by
  have cases' : k = 0 ∨ k = 1 := by omega
  have spec : ∀ a b : Bool, (BitVec.ofBool b ++ BitVec.ofBool a)[0] = a ∧
      (BitVec.ofBool b ++ BitVec.ofBool a)[1] = b := by decide +kernel
  have val := spec (!s (c.tap 0)) (!s (c.tap 1))
  rcases cases' with rfl|rfl
  · exact val.1
  exact val.2

theorem raw_eq (first : s c.data = r c.data) (second : s c.aux = r c.aux) :
    c.raw s = c.raw r := by
  unfold data aux at *
  have a : lane c.program = 0 ∨ lane c.program = 1 := by omega
  rcases a with a|a <;> simp [a,flip] at first second <;> simp [raw,first,second]

theorem history (eq : view c.data c.aux g = view c.data c.aux h) :
    g.map c.raw = h.map c.raw := by
  induction g generalizing h
  · cases h <;> simp_all [view]
  rename_i s g ih
  cases h
  · simp [view] at eq
  simp only [view,List.map_cons,List.cons.injEq,Prod.mk.injEq] at eq
  rw [List.map_cons,List.map_cons,c.raw_eq eq.1.1 eq.1.2,ih eq.2]

theorem value (on : c.save h s = true) :
    event (c.look h) (c.raw s) = [!s c.data] := by
  have enabled : (fill (c.look h) 0 (c.raw s)).captures = true := on
  unfold event State.rxEvent
  rw [if_pos enabled]
  have current := (c.once h).current (save_stream enabled)
  simp only [fill,current]
  exact congrArg (fun b => [b]) (c.level s (lane c.program))

theorem collected_eq (h : Log W) :
    collected a c.program c.count (h.map c.raw) =
      ((bits c.save c.data h).map Bool.not).reverse := by
  induction h
  · rfl
  rename_i s h ih
  rw [List.map_cons,collected,ih,bits]
  by_cases on : c.save h s = true
  · rw [if_pos on,List.map_cons,List.reverse_cons]
    exact congrArg _ (c.value on)
  have no : (fill (c.look h) 0 (c.raw s)).captures ≠ true := on
  have nil : event (c.look h) (c.raw s) = [] := if_neg no
  rw [if_neg on]
  exact (congrArg (List.append _) nil).trans (List.append_nil _)

theorem compare (l : (c.run g).phase = .completed)
    (d : (c.run h).phase = .completed) :
    (bits c.save c.data g).length = (bits c.save c.data h).length ∧
    (bits c.save c.data g = bits c.save c.data h →
      fill (c.run g) 0 0 = fill (c.run h) 0 0) := by
  unfold run at *
  obtain ⟨size,eq⟩ := ordinary l d
  rw [c.collected_eq,c.collected_eq] at size eq
  exact ⟨by simpa using size,fun same => eq (by rw [same])⟩

theorem fixed (cond : ¬Open c.program) :
    ∃ b, ∀ g s, c.save g s = true → s c.data = b := by
  refine ⟨!(chosen c.program).guard.expected[(lane c.program).val],?_⟩
  intro g s on
  have eq := (c.once g).fixed cond on
  rw [c.level] at eq
  rw [← eq,Bool.not_not]
  rfl

theorem other (eq : s c.aux = r c.aux) :
    (c.raw s)[(flip (lane c.program)).val] = (c.raw r)[(flip (lane c.program)).val] := by
  rw [c.level,c.level]
  exact congrArg Bool.not eq

end Port

end Pinwheel.Collective.Seven.Machine
