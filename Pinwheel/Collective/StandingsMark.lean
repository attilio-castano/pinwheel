import Pinwheel.Collective.StandingsInactive

/-! Mark a first zero. Until this position all local bits are ones, so no rival can preempt payment. -/
namespace Pinwheel.Collective.Standings

open Duplex (Action Pair States Phase Offer payD payR vote next play off offers initial full empty)
open Inhibit (Group Counter plus)

variable {ι : Type} {g : Group ι} {s : States ι} {u : Action ι} {w v : List (Action ι)}
  {i j : ι} {k n m t x y z : Nat}
variable {a b c h : Field ι} {p q : Column ι} {xs ys : List (Column ι)}
  {zs : List Nat}
variable {f : ι → Nat} {d : Nat} {rs : List (List (Column ι))}

def flag (h : Field ι) (b : Field ι) : Field ι := fun i => h i && b i

def mark (h : Field ι) : List (Field ι) → List (Column ι)
  | [] => []
  | b::us => ⟨b,h⟩ :: mark (flag h b) us

def label (us : List (Field ι)) (i : ι) := Radix.value (us.map (fun b => b i))

def hasZero (us : List (Field ι)) (i : ι) := us.any fun b => !b i

def always : Field ι := fun _ => true

def never : Field ι := fun _ => false

variable {us vs : List (Field ι)}

theorem label_fit (us : List (Field ι)) (i : ι) : label us i < 2^us.length := by
  simpa [label] using Radix.fits (us.map fun b => b i)

theorem raw : bits (mark h us) i = us.map fun b => b i := by
  induction us generalizing h
  · rfl
  rename_i b us ih
  rw [mark,List.map_cons]
  exact congrArg (List.cons _) ih

theorem valid : Same us.length (label us) (mark h us) := by
  constructor
  · induction us generalizing h
    · rfl
    · simp [mark, *]
  · exact fun i => congrArg Radix.value raw

theorem still (hi : Member g c i) (l : Live s i) (b : p.high i = true) :
    Live (next g (digit c p) s) i := by
  exact (keep hi).mpr ⟨l,b.trans (present.mpr ⟨i,hi,l,b⟩).symm⟩

theorem muted (hi : Member g c i) (l : ¬Live s i) :
    cost g s (scan c xs) i = 0 := by
  induction xs generalizing s
  · rfl
  rename_i p xs ih
  have e : off (s i) = true := by simpa [off,Live] using l
  have n : ¬Live (next g (digit c p) s) i := fun y => l ((keep hi).mp y).1
  change quietAt (digit c p) s i + cost g (next g (digit c p) s) (scan c xs) i = _
  simp [quietAt,e,ih n]

theorem tick (hi : Member g c i) (l : Live s i) :
    quietAt (digit c p) s i = (p.mark i && !p.high i).toNat := by
  unfold Live at l
  cases b : p.high i <;> cases e : p.mark i <;>
    simp [quietAt,digit,l,off,b,e,hi.2] <;> rfl

theorem bill (hi : Member g c i) (l : Live s i) :
    cost g s (scan c (mark h us)) i = (h i && hasZero us i).toNat := by
  induction us generalizing s h
  · simp [cost,scan,mark,hasZero]
  rename_i b us ih
  let p : Column ι := ⟨b,h⟩
  let r := next g (digit c p) s
  change quietAt (digit c p) s i + cost g r (scan c (mark (flag h b) us)) i = _
  rw [tick hi l]
  by_cases a : Live r i
  · rw [ih a]
    cases v : b i <;> simp [p,hasZero,v,flag]
  · have u : b i = false := Bool.eq_false_iff.mpr (fun e => a (still (p:=p) hi l e))
    rw [muted hi a]
    simp [hasZero,p,u]

theorem king (hi : Member g c i) (l : Live s i) (h0 : hasZero us i = false) :
    Live (result g c s (mark h us)).finish i := by
  induction us generalizing s h
  · exact l
  rename_i b us ih
  have e : b i = true ∧ hasZero us i = false := by simpa [hasZero] using h0
  exact ih (h:=flag h b) (still (p:=⟨b,h⟩) hi l e.1) e.2

end Pinwheel.Collective.Standings
