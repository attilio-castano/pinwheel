import Pinwheel.Collective.TallyRuns

/-! Inserting active positions is monotone for both statistics, but the union obeys a stronger bound. -/
namespace Pinwheel.Collective.Tally

variable {a b : Bool} {w v : List Bool} {α : Type} {u : List α} {f g : α → Bool}

def CostsLE (w v : List Bool) := X w ≤ X v ∧ Y w ≤ Y v

theorem raise (inc : ∀ m, f m = true → g m = true) (u : List α) :
    CostsLE (u.map f) (u.map g) ∧ CostsLE (u.tail.map f) (u.tail.map g) := by
  induction u
  · exact ⟨⟨Int.le_refl _,Int.le_refl _⟩,⟨Int.le_refl _,Int.le_refl _⟩⟩
  rename_i m rest ih
  refine ⟨?_,ih.1⟩
  simp only [List.map_cons]
  unfold CostsLE at *
  by_cases t : f m = true
  · have t' := inc m t
    rw [t,t']
    cases rest
    · exact ⟨Int.le_refl _,Int.le_refl _⟩
    rename_i c w
    have ip := ih.2
    simp only [List.tail_cons] at ip
    have bit : (f c).toNat ≤ (g c).toNat := by
      have := inc c
      cases a : f c <;> cases b : g c <;> simp_all only [Bool.toNat_true,Bool.toNat_false] <;> omega
    simp only [List.map_cons,trueY,trueX,List.tail_cons]
    omega
  have := turnOn (rest.map g)
  cases gg : g m <;> simp [t] <;> omega

def join (f g : α → Bool) (m : α) := f m || g m
def extra (f g : α → Bool) (m : α) := f m && !g m

theorem unionC (f g : α → Bool) (u : List α) :
    C (u.map (join f g)) = C (u.map g) + C (u.map (extra f g)) := by
  induction u
  · rfl
  rename_i m w ih
  simp only [List.map_cons]
  have p : extra f g m = (f m && !g m) := rfl
  have q : join f g m = (f m || g m) := rfl
  rw [p,q]
  cases f m <;> cases g m <;> simp <;> omega

theorem merge (f g : α → Bool) (u : List α) :
    X (u.map (join f g)) ≤ X (u.map g)+Y (u.map f)+
      min (X (u.map f)) ((u.length : Int)+1-2*Y (u.map g)) := by
  have a := (raise (f := extra f g) (g := f) (by simp [extra]; grind) u).1
  have b := (raise (f := extra f g) (g := (!·) ∘ g) (by simp [extra]) u).1
  have c := (raise (f := g) (g := join f g) (by simp [join]; grind) u).1
  have d := unionC f g u
  have e := gap (u.map g)
  have t := (increments ((u.map g).map (!·))).1
  have len := blank (u.map g)
  simp only [List.map_map,List.length_map] at e t len
  unfold CostsLE X at *
  omega

end Pinwheel.Collective.Tally
