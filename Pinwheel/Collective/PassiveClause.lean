import Pinwheel.Collective.PassiveSorted

/-! One failed conjunction has a witness row. If flipping a row
turns failure to success, that row must be the unique witness. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}
variable {l : List (Pattern p q)} {h g : Pattern p q}
variable {m : Nat} {b : Trial p q}

def missing (l : List (Pattern p q)) (z : Panel p q) := ∀ g ∈ l, ¬land g z

def region (c : Pattern p q) (l : List (Pattern p q)) (z : Panel p q) :=
  land c z ∧ missing l z

def tracks (u : Trial p q) (c g : Pattern p q) (e : Face p q) (w : Switches p) :=
  ∀ i, ¬u (fill e (flip w i)) → Relevant (c i) (g i) (e i)

theorem missing.cons {z : Panel p q} :
    missing (g::l) z ↔ ¬land g z ∧ missing l z := by
  simp [missing]

theorem owner (off : ¬land g (fill e w)) (hit : land g (fill e (flip w i)))
    (yes : land g (fill e (flip w j))) : i = j := by
  obtain ⟨a,miss⟩ := not_forall.mp off
  have eq (b : Fin p) (live : land g (fill e (flip w b))) : a = b := by
    apply byContradiction
    intro ne
    exact miss (by simpa [fill,flip,ne] using live a)
  exact (eq _ hit).symm.trans (eq _ yes)

theorem turns (on : land c (fill e w)) (off : ¬land g (fill e w))
    (hit : land g (fill e (flip w i))) : Relevant (c i) (g i) (e i) := by
  by_cases all : ∀ v, (c i).read (lift (e i) v)
  · refine Or.inr ⟨all,flip w i i,w i,hit i,?_⟩
    intro here
    apply off
    intro j
    by_cases same : j = i
    · subst j; exact here
    simpa [fill,flip,same] using hit j
  obtain ⟨v,bad⟩ := not_forall.mp all
  exact Or.inl ⟨w i,v,on i,bad⟩

theorem firstClause (inside : region c [g] (fill e w)) :
    tracks (region c [g]) c g e w := by
  intro i bad
  by_cases ok : land c (fill e (flip w i))
  · apply turns inside.1 (inside.2 g List.mem_cons_self)
    exact byContradiction (fun no => bad ⟨ok,by simpa [missing] using no⟩)
  exact Or.inl (land.cut inside.1 ok)

end Pinwheel.Collective.Passive
