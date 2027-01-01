import Pinwheel.Collective.RadixClocks

/-! A query in a priority branch with no split preserves the entire eligibility vector. -/
namespace Pinwheel.Collective.Election

open Inhibit Radix

variable {ι : Type} {i j : ι} {g : Group ι} {s r : States ι}

structure Round (ι : Type) where
  key : ι → Bool
  field : ι → Bool
  flag : ι → Bool

variable {c : Round ι} {xs : List (Round ι)}

def packet (c : Round ι) : Command ι :=
  ⟨true,true,fun i => if c.field i then c.flag i else c.key i,
    fun i => !c.field i && !c.key i⟩

/-- Agree how to use a test until the first split. In field mode the
underlying priority bit stays constant, and offers are unconstrained. -/
def Aligned (i j : ι) : List (Round ι) → Prop
  | [] => True
  | c::xs => c.field i = c.field j ∧ (c.field i = true → c.key i = c.key j) ∧
      (c.key i = c.key j → Aligned i j xs)

def Valid (g : Group ι) (s : States ι) (xs : List (Round ι)) :=
  ∀ i ∈ g, Live s i → ∀ j ∈ g, Live s j → Aligned i j xs

def Agree (g : Group ι) (s r : States ι) := ∀ i ∈ g, muted (s i) = muted (r i)

theorem Agree.live (a : Agree g s r) (hi : i ∈ g) : Live s i ↔ Live r i := by
  unfold Live
  rw [a _ hi]

theorem Agree.present (a : Agree g s r) (h : Active g r) (c : Round ι) :
    Inhibit.present g (packet c) s = true := by
  obtain ⟨i,hi,b⟩ := h
  exact Active.fed (g:=g) (s:=s) ⟨i,hi,(a.live hi).mpr b⟩ c.key

theorem Agree.says (a : Agree g s r) (c : Round ι) :
    yes g (packet c) s = true ↔ ∃ i ∈ g, Live r i ∧ (packet c).offer i = true := by
  change top g s (packet c).offer = true ↔ _
  rw [one_iff]
  apply exists_congr
  intro i
  by_cases hi : i ∈ g
  · rw [a.live hi]
  · simp [hi]

theorem election (a : Agree g s r) (v : Valid g r (c::xs)) (hi : i ∈ g)
    (li : Live r i) (e : c.field i = false) :
    yes g (packet c) s = top g r c.key := by
  apply Bool.eq_iff_iff.mpr
  rw [a.says,one_iff]
  apply exists_congr
  intro j
  by_cases hj : j ∈ g
  · by_cases lj : Live r j
    · have f := (v i hi li j hj lj).1
      simp [packet,← f,e]
    · simp [lj]
  · simp [hj]

theorem field (a : Agree g s r) (v : Valid g r (c::xs)) (hi : i ∈ g)
    (li : Live r i) (e : c.field i = true) :
    yes g (packet c) s = true ↔ ∃ j ∈ g, Live r j ∧ c.flag j = true := by
  rw [a.says]
  apply exists_congr
  intro j
  by_cases hj : j ∈ g
  · by_cases lj : Live r j
    · have f := (v i hi li j hj lj).1
      simp [packet,← f,e]
    · simp [lj]
  · simp [hj]

theorem Valid.constant (v : Valid g r (c::xs)) (hi : i ∈ g) (li : Live r i)
    (e : c.field i = true) : c.key i = top g r c.key := by
  apply Bool.eq_iff_iff.mpr
  rw [one_iff]
  constructor
  · exact fun b => ⟨i,hi,li,b⟩
  · rintro ⟨j,hj,lj,b⟩
    exact ((v i hi li j hj lj).2.1 e).trans b

theorem Agree.step (a : Agree g s r) (h : Active g r) (v : Valid g r (c::xs)) :
    Agree g (next g (packet c) s) (rest g r c.key) := by
  intro i hi
  unfold rest next
  rw [tail_pins,tail_pins,a.present h,h.fed,a i hi]
  change (true && (muted (r i) || yes g (packet c) s && (!c.field i && !c.key i))) =
    (true && (muted (r i) || top g r c.key && !c.key i))
  by_cases li : Live r i
  · cases e : c.field i
    · rw [election a v hi li e]; simp
    · rw [← v.constant hi li e]
      cases c.key i <;> simp
  · have m : muted (r i) = true := by simpa [Live] using li
    simp [m]

theorem Valid.tail (v : Valid g r (c::xs)) (h : Active g r) :
    Valid g (rest g r c.key) xs := by
  intro i hi li j hj lj
  obtain ⟨a,u⟩ := (keep h hi).mp li
  obtain ⟨b,z⟩ := (keep h hj).mp lj
  exact (v i hi a j hj b).2.2 (u.trans z.symm)

end Pinwheel.Collective.Election
