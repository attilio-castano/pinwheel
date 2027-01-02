import Pinwheel.Collective.SubscriptionFrontier

/-! A call to a reserved name pages exactly its own subscribers.
When the first five names are reserved, one word can page all of them. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {g : Nat} {p : Fin (seats g) → Bool} {i j : Fin (seats g)} {x y : Name}

def page (g : Nat) (p : Fin (seats g) → Bool) (y : Name) :=
  program 3 5 (homes g) (alternates g) p (fun _ => y)

def beacon : Name := [1,1,1,1,1]

theorem listed (i : Fin (seats g)) :
    homes g i ∈ layer (grid 3 5) 4 ∧ homes g i ∉ reservedNames g := by
  exact available_name.mp (owner_mem i)

theorem local_group (q : y ∈ reservedNames g) :
    heard (page g p y) i j ↔ p i = true ∧ alternates g i = y := by
  obtain ⟨t,w⟩ := (packed g).in_layer q
  have e (i : Fin (seats g)) : ¬below (homes g i) y := by
    intro m
    have z := layer_exact _ (listed i).1 _ ((packed g).1 q) m
    exact (listed i).2 (z.symm ▸ q)
  rw [page,(book g).dial_group t e]
  apply and_congr_right
  intro _
  have a := ((book g).neighbors i).valid.2
  have r := (mem_layer.mp (listed i).1).2
  exact ⟨fun m => (weight m).2 (a.trans (r.trans w.symm)),fun b => by rw [b]; exact Stars.refl _⟩

def covers : Name → Name → Bool
  | [],[] => true
  | a::x,b::y => (a == 0 || a == b) && covers x y
  | _,_ => false

theorem covers_iff : covers x y = true ↔ below x y := by
  induction x generalizing y <;> cases y <;> simp_all [covers,below]

theorem lit_five : ((layer (grid 3 5) 4).filter (fun x => covers x beacon)) ⊆ reservedNames 5 := by
  decide +kernel

theorem centers_lit : ∀ y ∈ reservedNames 5, covers y beacon = true := by
  decide +kernel

theorem home_dark (i : Fin (seats 5)) : ¬below (homes 5 i) beacon := by
  intro b
  exact (listed i).2 (lit_five (List.mem_filter.mpr ⟨(listed i).1,covers_iff.mpr b⟩))

theorem backup_lit (i : Fin (seats 5)) :
    below (alternates 5 i) beacon ↔ alternates 5 i ≠ homes 5 i := by
  constructor
  · exact fun b e => home_dark i (e ▸ b)
  intro q
  have z := (lookup_cases (u:=3) (holes:=reservedNames 5) (x:=homes 5 i)).resolve_left q
  exact covers_iff.mp (centers_lit _ z.1)

theorem together (p : Fin (seats 5) → Bool) (i j : Fin (seats 5)) :
    heard (page 5 p beacon) i j ↔ Flexible (phone 5 p) i := by
  have b : possible (grid 3 5) beacon := by simp [grid,beacon,possible]
  rw [page,(book 5).dial_group b home_dark,backup_lit,phone,(book 5).option]

theorem live :
    seats 5 = 400 ∧ volunteers (phone 5 (fun _ => true)) = 40 ∧
    ∀ p : Fin (seats 5) → Bool, Isolates (phone 5 p)
      ∧ ∀ i j, heard (page 5 p beacon) i j ↔ p i = true ∧ alternates 5 i ≠ homes 5 i := by
  obtain ⟨a,b,c⟩ := curve (g:=5) (by decide)
  refine ⟨by omega,c,fun p => ⟨(a p).1,?_⟩⟩
  intro i j
  rw [together,phone,(book 5).option]

end Pinwheel.Collective.Subscription
