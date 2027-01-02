import Pinwheel.Collective.FivePair

/-! Take any three bundles as new senders. The high-price scenarios
are all three or any two. The low-price scenarios are none or just one. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback Feedback.Index
open Feedback.Rate (wide total along)

variable {n : Nat} {a b c x : SetOf n} {f : SetOf n → Bool}
variable {w : Word n} {l h d : Nat}

abbrev Slot := Fin 3
abbrev View (α : Type) := Bool → Option Slot → α

def trio {α : Type} (a b c : α) (i : Slot) :=
  if i = 0 then a else if i = 1 then b else c

inductive Test where
  | low
  | ask (p : Slot → Bool)

/-- Ask for the voltage levels of three participants. An absent
participant leaves the wire high. A common zero is always available. -/
def level : Test → View Bool
  | .low, _, _ => false
  | .ask _, false, none => true
  | .ask p, false, some i => p i
  | .ask p, true, none => p 0 && p 1 && p 2
  | .ask p, true, some i => trio (p 1 && p 2) (p 0 && p 2) (p 0 && p 1) i

def bundles (a b c : SetOf n) : View (SetOf n)
  | false, none => fun _ => false
  | false, some i => trio a b c i
  | true, none => unite (unite a b) c
  | true, some i => trio (unite b c) (unite a c) (unite a b) i

def offer (a b c : SetOf n) (g : Flag n) : Test :=
  if g.val (fun _ => false) then .low
  else .ask (trio (!g.val a) (!g.val b) (!g.val c))

def trace (ts : List Test) : View (List Bool) :=
  fun s i => ts.map fun t => level t s i

def Example (ts : List Test) (l h : Nat) :=
  ∀ s i, (action (trace ts s i) wide).Perm wide ∧
    total true wide (trace ts s i) = if s then h else l

def Excludes := ∀ {ts l h}, Example ts l h → h ≤ l

theorem three (i : Slot) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i
  decide +kernel

theorem offered (a b c : SetOf n) (g : Flag n) (s i) :
    level (offer a b c g) s i = !g.val (bundles a b c s i) := by
  unfold offer
  split
  · rename_i zero
    have h := readSub (x := fun _ => false) (y := bundles a b c s i) (by simp [sub]) g
    rw [zero,Bool.true_or] at h
    rw [← h]
    rfl
  rename_i none
  have off := Bool.eq_false_iff.mpr none
  cases i
  · cases s <;> simp [trio,level,bundles,g.property,off,Bool.and_assoc]
  rename_i i
  rcases three i with rfl | rfl | rfl <;> cases s <;> simp [trio,level,bundles,g.property]

theorem trace_eq (w : Word n) (a b c : SetOf n) (s i) :
    trace (w.map (offer a b c)) s i = send w (bundles a b c s i) := by
  simp only [trace,send,Colors.read,List.map_map, Function.comp_def,offered]

theorem costs (inc : Increasing f)
    (ha : f a = false) (hb : f b = false) (hc : f c = false)
    (ab : f (unite a b) = true) (ac : f (unite a c) = true) (bc : f (unite b c) = true)
    (s i) : f (bundles a b c s i) = s := by
  cases i
  · cases s
    · exact below inc (by simp [bundles,sub]) ha
    exact inc _ _ (left _ _) ab
  rename_i i
  rcases three i with rfl | rfl | rfl <;> cases s <;> simp [trio,bundles,ha,hb,hc,ab,ac,bc]

theorem reduce (ok : Decides w f l h) (inc : Increasing f) (t : Triangle f) :
    ∃ ts, Example ts l h := by
  obtain ⟨a,b,c,p,q,r,ab,ac,bc⟩ := t
  refine ⟨w.map (offer a b c),fun s i => ?_⟩
  rw [trace_eq]
  refine ⟨ok.1 _,?_⟩
  change price w _ = _
  rw [ok.2,costs inc p q r ab ac bc]

theorem classification (order : Choice.Ordered) (forbid : Excludes)
    (loss : f x = false) (step : 0 < d) : Premium f d ↔ Two f := by
  constructor
  · rintro ⟨w,l,ok⟩
    have inc := ok.increasing order (by omega)
    apply twoMasks inc loss
    intro bad
    obtain ⟨ts,ex⟩ := reduce ok inc bad
    have := forbid ex
    omega
  exact fun p => twoEnough p d

end Pinwheel.Collective.Five
