import Std

/-! One clock input, one local feedback net and at most one hit per frame. -/
namespace Pinwheel.Collective.SelfClock

structure Frame where
  gate : Nat → Bool
  drive : Nat → Bool

variable {K i j a b d n r t s k x y z : Nat}
  {q u v : Option Nat} {c : Frame} {w l h : List Frame}

def forced (c : Frame) (j : Nat) := c.gate j && c.drive j

def seek (K : Nat) (c : Frame) (b : Nat) :=
  (List.range K).find? fun j => decide (b ≤ j) && forced c j

def step (K : Nat) (c : Frame) : Option Nat → Option Nat
  | none => seek K c 0
  | some i => if c.gate i then some i else seek K c (i+1)

def valid (K : Nat) : Option Nat → Prop
  | none => True
  | some i => i < K

def skip : Option Nat → Nat
  | none => 1
  | some _ => 0

def run (K : Nat) (q : Option Nat) : List Frame → Option Nat × Nat
  | [] => (q,0)
  | c::cs => let p := step K c q
             let out := run K p cs
             (out.1,skip p + out.2)

def Leads (K : Nat) (w : List Frame) (q u : Option Nat) (n : Nat) :=
  run K q w = (u,n)

def Maps (K : Nat) (w : List Frame) (i j n : Nat) :=
  Leads K w (some i) (some j) n

def fee (i j : Nat) : Nat := if j < i then 1 else 0

theorem found (eq : seek K c b = some i) :
    i < K ∧ b ≤ i ∧ c.gate i = true ∧ c.drive i = true := by
  have mem := List.mem_of_find?_eq_some eq
  have pos := List.find?_some eq
  simp [forced] at mem pos
  exact ⟨mem,pos⟩

theorem missed : seek K c b = none ↔
    ∀ i, i < K → b ≤ i → forced c i = false := by
  simp [seek, List.find?_eq_none]

theorem valid_step (hq : valid K q) : valid K (step K c q) := by
  have aux : ∀ b, valid K (seek K c b) := by
    intro b
    cases eq : seek K c b
    · trivial
    · exact (found eq).1
  cases q
  · exact aux 0
  · simp only [step]
    split
    · exact hq
    · exact aux _

theorem advance (eq : step K c (some i) = some j) :
    i = j ∨ i < j ∧ j < K ∧ c.gate j = true ∧ c.drive j = true := by
  simp only [step] at eq
  split at eq
  · exact .inl (Option.some.inj eq)
  · have ⟨a,b,h⟩ := found eq
    exact .inr ⟨b,a,h⟩

theorem run_append (q : Option Nat) (w l : List Frame) :
    run K q (w ++ l) =
      let a := run K q w
      let b := run K a.1 l
      (b.1, a.2 + b.2) := by
  induction w generalizing q
  · simp [run]
  · simp [run, *, Nat.add_assoc]

theorem Leads.seq (a : Leads K w q u n) (b : Leads K l u v r) :
    Leads K (w ++ l) q v (n+r) := by
  unfold Leads at *
  simp only [run_append,a,b]

theorem Maps.seq (a : Maps K w i j n) (b : Maps K l j k r) :
    Maps K (w ++ l) i k (n+r) := by
  exact Leads.seq a b

theorem Maps.lower (h : Maps K w i j n) : fee i j ≤ n := by
  unfold Maps Leads at h
  induction w generalizing i n
  · simp [run] at h
    simp [fee, h.1]
  · rename_i c w ih
    cases e : step K c (some i)
    · simp [run,e,skip] at h
      unfold fee
      split <;> omega
    · rename_i x
      simp [run,e,skip] at h
      have h₁ := advance e
      have h₂ := ih (i:=x) (n:=n) (Prod.ext h.1 h.2)
      unfold fee at *
      split at h₂ <;> split <;> omega

end Pinwheel.Collective.SelfClock
