import Pinwheel.Collective.FlowMove

/-! Pull a schedule back to a larger group. Require precisely the represented
roles to be present, including when a type has unused labels. -/
namespace Pinwheel.Collective.Flow.Copy

open Duplex

variable {α ι σ : Type} {f : α → ι} {g : List ι} {q : List α} {u : Action ι}
  {a : States α} {p : σ → States ι} {s : Pool ι} {b : Pair} {k : σ} {j : α}
  {w : List (Action ι)}

def action (f : α → ι) (u : Action ι) : Action α :=
  ⟨u.offer ∘ f,u.drop ∘ f,u.keep⟩

def expand (f : α → ι) (r : Report ι) : Report α :=
  ⟨r.finish ∘ f,r.words,r.offers ∘ f,r.holds ∘ f⟩

def image (q : List α) (f : α → ι) (g : List ι) :=
  ∀ i, i ∈ g ↔ ∃ j ∈ q, f j = i

/-- Each individual agrees with some run. There is also one run
in which all the roles have a corresponding live representative. -/
structure Related (q : List α) (f : α → ι) (g : List ι) (a : States α)
    (p : σ → States ι) : Prop where
  member : ∀ j ∈ q, f j ∈ g
  each : ∀ j, ∃ k, a j = p k (f j)
  together : ∃ k, ∀ i ∈ g, ∃ j ∈ q, f j = i ∧ a j = p k i

theorem contributes (e : a j = p k (f j)) :
    offers (action f u) a j = offers u (p k) (f j) := by
  simp [offers,e,action]

theorem Related.any (h : Related q f g a p) {o : Offer} {z : Bool}
    (r : ∀ k, (g.any fun i => offers u (p k) i == o) = z) :
    (q.any fun i => offers (action f u) a i == o) = z := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro v
    obtain ⟨i,m,t⟩ := List.any_eq_true.mp v
    obtain ⟨l,e⟩ := h.each i
    rw [contributes e] at t
    rw [←r l]
    exact List.any_eq_true.mpr ⟨_,h.member _ m,t⟩
  intro v
  obtain ⟨l,t⟩ := h.together
  obtain ⟨i,m,k⟩ := List.any_eq_true.mp ((r l).trans v)
  obtain ⟨j,n,rfl,e⟩ := t i m
  exact List.any_eq_true.mpr ⟨j,n,by rw [contributes e]; exact k⟩

theorem Related.same (h : Related q f g a p) (r : ∀ k, vote g u (p k) = b) :
    vote q (action f u) a = b := by
  have l := h.any (o:=.left) (u:=u) (z:=b.left) fun k => congrArg Pair.left (r k)
  have t := h.any (o:=.right) (u:=u) (z:=b.right) fun k => congrArg Pair.right (r k)
  rw [vote,l,t]

theorem Related.advance (h : Related q f g a p) (r : ∀ k, vote g u (p k) = b)
    (e : a j = p k (f j)) : next q (action f u) a j = next g u (p k) (f j) := by
  rw [next,h.same r,e,next,r k]; rfl

theorem Related.after (h : Related q f g a p) (r : ∀ k, vote g u (p k) = b) :
    Related q f g (next q (action f u) a) (fun k => next g u (p k)) := by
  refine ⟨h.member,?_,?_⟩
  · intro j
    obtain ⟨k,e⟩ := h.each j
    exact ⟨k,h.advance r e⟩
  obtain ⟨k,l⟩ := h.together
  refine ⟨k,?_⟩
  intro i m
  obtain ⟨j,n,rfl,e⟩ := l i m
  exact ⟨j,n,rfl,h.advance r e⟩

def sameSite (f : α → ι) (x : Summary α) (y : Summary ι) (j : α) :=
  x.finish j = y.finish (f j) ∧ x.relayHits j = y.relayHits (f j) ∧
    x.detectorHits j = y.detectorHits (f j)

theorem Related.replay {xs : List Pair} (h : Related q f g a p)
    (r : ∀ k, (play g (p k) w).words = xs) :
    (play q a (w.map (action f))).words = xs ∧
      ∀ k j, a j = p k (f j) → sameSite f (play q a (w.map (action f))) (play g (p k) w) j := by
  induction w generalizing xs a p
  · obtain ⟨l,_⟩ := h.together
    exact ⟨r l,fun _ _ e => ⟨e,rfl,rfl⟩⟩
  rename_i u w ih
  obtain ⟨l,_⟩ := h.together
  cases xs
  · have t := r l
    simp [play] at t
  rename_i b xs
  simp only [play,List.cons.injEq] at r
  have v := fun k => (r k).1
  obtain ⟨e,t⟩ := ih (h.after v) (fun k => (r k).2)
  rw [List.map_cons,play]
  refine ⟨by simp only [h.same v,e],?_⟩
  intro k j m
  have z := h.advance v m
  obtain ⟨f₁,t₁,s₁⟩ := t k j z
  simp only [sameSite,play,payR,payD,contributes m,z,f₁,t₁,s₁,and_self]

end Pinwheel.Collective.Flow.Copy
