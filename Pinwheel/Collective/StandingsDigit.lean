import Pinwheel.Collective.StandingsSilence
import Pinwheel.Collective.RadixNumber

/-! A temporary loss uses the late phase. Permanent retirement uses the early one. -/
namespace Pinwheel.Collective.Standings

open Duplex (Action Pair States Phase Offer payD payR vote next play off offers initial full empty)
open Inhibit (Group Counter plus)

variable {ι : Type} {g : Group ι} {s : States ι} {u : Action ι} {w v : List (Action ι)}
  {i j : ι} {k n m t x y z : Nat}

abbrev Field (ι : Type) := ι → Bool

structure Column (ι : Type) where
  high : Field ι
  mark : Field ι

/-- c selects real participants. A cover port always supplies A during comparisons. -/
def digit (c : Field ι) (p : Column ι) : Action ι :=
  ⟨fun i => if c i && p.high i then .right else
      if c i && p.mark i then .silent else .left,
    fun i => ⟨false,c i && !p.high i⟩,full⟩

def load (c a : Field ι) : Action ι :=
  ⟨fun _ => .left,fun i => ⟨c i && !a i,false⟩,full⟩

def retire (c : Field ι) : Action ι :=
  ⟨fun i => if c i then .left else .silent,fun i => ⟨c i,false⟩,⟨true,false⟩⟩

def Member (g : Group ι) (c : Field ι) (i : ι) := i ∈ g ∧ c i = true

def Live (s : States ι) (i : ι) := s i = .live

def Early (s : States ι) (i : ι) := s i = .a4 ∨ s i = .a5

def Boundary (g : Group ι) (c : Field ι) (s : States ι) :=
  ∀ i, Member g c i → Live s i ∨ Early s i

def Active (g : Group ι) (c : Field ι) (s : States ι) :=
  ∃ i, Member g c i ∧ Live s i

def top (g : Group ι) (c : Field ι) (s : States ι) (p : Column ι) :=
  (vote g (digit c p) s).right

variable {a b c h : Field ι} {p q : Column ι} {xs ys : List (Column ι)}
  {zs : List Nat}

theorem sees :
    offers (digit c p) s i = .right ↔ c i = true ∧ Live s i ∧ p.high i = true := by
  simp only [offers,digit,Duplex.state,off,Live]
  cases s i <;> cases c i <;> cases p.high i <;> cases p.mark i <;> decide +kernel

theorem present : top g c s p = true ↔ ∃ i, Member g c i ∧ Live s i ∧ p.high i = true := by
  simp [top,vote,sees,Member,and_assoc]

theorem head_le (hi : Member g c i) (live : Live s i) :
    (p.high i).toNat ≤ (top g c s p).toNat := by
  cases e : p.high i
  · simp
  · rw [present.mpr ⟨i,hi,live,e⟩]
    exact Nat.le_refl _

theorem remains : Live (next g (digit c p) s) i ↔
    Live s i ∧ ¬(top g c s p = true ∧ c i = true ∧ p.high i = false) := by
  unfold Live next
  change Duplex.update (s i) ⟨_,top g c s p⟩ full ⟨false,c i && !p.high i⟩ = .live ↔ _
  cases s i <;> simp [Duplex.update,full] <;> split <;> simp_all

theorem keep (hi : Member g c i) :
    Live (next g (digit c p) s) i ↔ Live s i ∧ p.high i = top g c s p := by
  rw [remains,hi.2]
  by_cases h : Live s i
  · have l := head_le (p:=p) hi h
    cases a : p.high i <;> cases b : top g c s p <;> simp [h,a,b] at l ⊢
  · simp [h]

theorem fixed : Early (next g (digit c p) s) i ↔ Early s i := by
  unfold Early next
  generalize vote g (digit c p) s = f
  cases s i <;> cases f.left <;> simp [Duplex.update,digit,full] <;> split <;> simp

theorem Active.step (h : Active g c s) (p : Column ι) : Active g c (next g (digit c p) s) := by
  cases e : top g c s p
  · obtain ⟨i,hi,l⟩ := h
    have u := head_le (p:=p) hi l
    refine ⟨i,hi,(keep hi).mpr ⟨l,?_⟩⟩
    cases b : p.high i <;> simp [b,e] at u ⊢
  · obtain ⟨i,hi,l,b⟩ := present.mp e
    exact ⟨i,hi,(keep hi).mpr ⟨l,b.trans e.symm⟩⟩

theorem loadA (h : Member g c i) : (vote g (load c a) initial).left = true := by
  simp only [vote,List.any_eq_true]
  exact ⟨i,h.1,rfl⟩

theorem start (h : Member g c i) : next g (load c a) initial i =
    if a i then .live else .a4 := by
  unfold next
  have f := loadA (a:=a) h
  simp only [Duplex.update,initial,f]
  cases e : a i <;> simp [load,h.2,e]

end Pinwheel.Collective.Standings
