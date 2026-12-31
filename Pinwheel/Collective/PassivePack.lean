import Pinwheel.Collective.PassiveHalf

/-! A mixed listening test is C and not B. At a matched point where
a single flip breaks that test, C must separate the endpoints, or C
holds throughout and B separates. Pack all possibilities together. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q t k : Nat} {a i j : Fin q} {b d : Bool}
variable {c f : Cube q} {x y : Edge q} {v w : Prop}

def Relevant (c f : Cube q) (x : Edge q) :=
  Cut c x ∨ ((∀ v, c.read (lift x v)) ∧ Cut f x)

def Packed (s : Edge q → Prop) := ∃ e, Pack s e

def exchange (i a j : Fin q) := if j = i then a else if j = a then i else j

def tag (i a : Fin q) (b : Bool) (u : Coins q) : Coins q :=
  fun j => if j = i then b else u (exchange i a j)

variable {s r : Edge q → Prop} {u z : Coins q}

theorem exchange.back (i a j : Fin q) : exchange i a (exchange i a j) = j := by
  by_cases h : j = i <;> by_cases h' : j = a <;> simp_all [exchange]

theorem tag.read (eq : tag i a b u = tag i a b z) (same : u a = z a) : u = z := by
  funext j
  by_cases h : j = a
  · rwa [h]
  have ne : exchange i a j ≠ i := by
    intro on
    apply h
    rw [←exchange.back i a j,on]
    simp [exchange]
  simpa only [tag,ne,if_false,exchange.back] using congrFun eq (exchange i a j)

theorem Half.atBit (h : Half s) (i : Fin q) (b : Bool) :
    ∃ e, Pack s e ∧ ∀ x, e x i = b := by
  obtain ⟨d,a,_,inj,fixed⟩ := h
  refine ⟨fun x => tag i a b (d x),?_,fun x => if_pos rfl⟩
  intro x y hx hy eq
  exact inj hx hy (tag.read eq ((fixed hx).trans (fixed hy).symm))

theorem Half.union (h : Half s) (g : Half r) (i : Fin q) :
    Packed (fun x => s x ∨ r x) := by
  obtain ⟨u,one,fst⟩ := h.atBit i false
  obtain ⟨z,two,snd⟩ := g.atBit i true
  have apart (x y) (eq : u x = z y) : False := by
    have := congrFun eq i
    simp [fst,snd] at this
  refine ⟨fun x => if s x then u x else z x,?_⟩
  intro x y hx hy eq
  dsimp only at eq
  split at eq <;> split at eq
  · exact one (by assumption) (by assumption) eq
  · exact False.elim (apart _ _ eq)
  · exact False.elim (apart _ _ eq.symm)
  exact two (hx.resolve_left (by assumption)) (hy.resolve_left (by assumption)) eq

theorem Packed.smaller (h : Packed s) (le : ∀ x, r x → s x) : Packed r := by
  obtain ⟨e,inj⟩ := h
  exact ⟨e,fun x y hx hy => inj (le x hx) (le y hy)⟩

theorem Relevant.ready (yes : Relevant c f x) : Ready c x := by
  rcases yes with cut|⟨both,_⟩
  · exact cut.ready
  exact Passive.ready (both True)

theorem packed (i : Fin q) (c f : Cube q) : Packed (Relevant c f) := by
  by_cases h : ∃ a, c.whole a
  · obtain ⟨a,full⟩ := h
    refine ⟨Prod.fst,?_⟩
    intro x y u r eq
    exact Prod.ext eq ((u.ready.whole full).trans (r.ready.whole full).symm)
  by_cases g : ∃ a, f.whole a
  · obtain ⟨a,full⟩ := g
    have fits (x) (t : Relevant c f x) : Fits c a x := by
      refine ⟨t.ready,?_⟩
      rcases t with cut|⟨_,cut⟩
      · exact Or.inl cut.spot
      exact Or.inr (cut.ready.whole full)
    exact ⟨mark c a,fun x y u r => mark.exact (fits _ u) (fits _ r)⟩
  apply ((half i (not_exists.mp h)).union (half i (not_exists.mp g)) i).smaller
  exact fun _ yes => Or.imp_right And.right yes

end Pinwheel.Collective.Passive
