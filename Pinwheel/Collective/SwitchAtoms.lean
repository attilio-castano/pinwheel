import Pinwheel.Collective.SelfClockFind

/-! A time slot resets exactly one pair or leaves the register unchanged. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}

def act (c : Frame) (j : Nat) : Option Nat → Option Nat
  | none => if forced c j then some j else none
  | some i => if i = j ∧ c.gate i = false then none else some i

def scan (c : Frame) (b n : Nat) (q : Option Nat) :=
  (List.range' b n).foldl (fun s j => act c j s) q

theorem next (c : Frame) (b n : Nat) (q : Option Nat) :
    scan c b (n+1) q = scan c (b+1) n (act c b q) := by
  simp [scan,List.range'_succ]

theorem passed (lt : i < b) :
    scan c b n (some i) = some i := by
  induction n generalizing b
  · rfl
  · rename_i n ih
    rw [next]
    simpa [act,Nat.ne_of_lt lt] using ih (b:=b+1) (by omega)

theorem empty : scan c b n none = seek (b+n) c b := by
  induction n generalizing b
  · exact (noMore (Nat.le_refl b)).symm
  · rename_i n ih
    rw [next]
    cases eq : forced c b
    · rw [pass eq,show b+(n+1)=b+1+n by omega]
      simpa [act,eq] using ih (b:=b+1)
    · rw [located (by omega) eq]
      simpa [act,eq] using passed (i:=b) (b:=b+1) (n:=n) (c:=c) (by omega)

theorem remaining (le : b ≤ i) (bound : i < b+n) :
    scan c b n (some i) = step (b+n) c (some i) := by
  induction n generalizing b
  · omega
  · rename_i n ih
    rw [next, show b+(n+1)=b+1+n by omega]
    rcases Nat.eq_or_lt_of_le le with e|lt
    · subst i
      cases a : c.gate b
      · simpa [act,a,step] using empty (c:=c) (b:=b+1) (n:=n)
      · simpa [act,a,step] using passed (c:=c) (i:=b) (b:=b+1) (n:=n) (by omega)
    · simpa [act,Nat.ne_of_gt lt] using ih lt (by omega)

theorem decompose (h : valid K q) : scan c 0 K q = step K c q := by
  cases q
  · simpa [step] using empty (c:=c) (b:=0) (n:=K)
  · rename_i i
    change i < K at h
    simpa using remaining (c:=c) (Nat.zero_le i) (n:=K) (by omega)

def effect (c d : Frame) (j : Nat) :=
  if c.gate j && (!d.gate j || c.drive j) then some j else none

theorem change (dif : act c j q ≠ act d j q) : act c j q = effect c d j := by
  cases q
  · cases h : c.gate j <;> cases e : d.gate j <;> cases b : c.drive j <;>
      simp [act,forced,effect,h,e,b] at dif ⊢
  · rename_i i
    by_cases eq : i = j
    · subst i
      cases h : c.gate j <;> cases e : d.gate j <;> simp [act,effect,h,e] at dif ⊢
    · simp [act,eq] at dif

theorem gate (dif : act c j q ≠ act d j q) :
    c.gate j ≠ d.gate j ∨ c.drive j ≠ d.drive j := by
  by_cases a : c.gate j = d.gate j
  · right
    intro b
    apply dif
    cases q
    · simp [act,forced,a,b]
    · rename_i i
      by_cases eq : i = j
      · simp [act,eq,a]
      · simp [act,eq]
  · exact .inl a

end Pinwheel.Collective.Switch
