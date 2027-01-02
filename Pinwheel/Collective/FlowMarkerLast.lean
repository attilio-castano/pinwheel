import Pinwheel.Collective.FlowMarker

/-! The last step would need to produce three patterns of early
holds. A compulsory early listener forces its partner to listen too. -/
namespace Pinwheel.Collective.Flow.Marker

open Duplex Screen Basis

variable {p q r : States Bool} {a : Action Bool} {i : Bool} {w : List (Action Bool)}
  {f c d : Pair} {s : Phase}

theorem early_vote (k : c.left = false) (u : hold (update s f c d) = .early) : f.left = true := by
  cases s <;> grind [update,hold]

theorem hears (h : s = .live) (u : hold (update s f c d) = .early) : d.left = true := by
  subst s
  grind [update,hold]

theorem shield (h : d.left = true) (v : f.left = true) (u : update s f c d = .live) :
    hold s = .late ∧ c.right = false := by
  cases s <;> grind [update,hold]

theorem partner (k : a.keep.left = false) (h : (a.drop i).left = true)
    (m : next sites a p i = .live) (u : hold (next sites a p (!i)) = .early) :
    hold (p i) = .late ∧ p (!i) = .live ∧ (a.drop (!i)).left = true ∧ a.keep.right = false := by
  have v := early_vote k u
  obtain ⟨y,z⟩ := shield h v m
  obtain ⟨j,t,_⟩ := source (a:=a) (p:=p) (o:=.left) (by decide) v
  have e : j ≠ i := fun h => by subst j; simp [t,hold] at y
  have o : p (!i) = .live := by cases i <;> cases j <;> grind
  exact ⟨y,o,hears o u,z⟩

theorem last (k : a.keep.left = false)
    (m : ∀ i, hold (next sites a r i) = .early)
    (z : oppositeSites .early (next sites a p) (next sites a q)) :
    a.keep = empty ∧ oppositeSites .late q p := by
  obtain ⟨pf,pt,qt,qf⟩ := z
  obtain ⟨i,t,_⟩ := source (a:=a) (p:=r) (o:=.left) (by decide) (early_vote k (m false))
  have j := hears t (m i)
  have f' : (a.drop false).left = true := by
    cases i
    · exact j
    exact (partner k j pt pf).2.2.1
  obtain ⟨l,w,y,e⟩ := partner k f' qf qt
  obtain ⟨h,s,_⟩ := partner (i:=true) k y pt pf
  refine ⟨?_,l,w,h,s⟩
  generalize a.keep = v at *
  cases v; simp_all [empty]

end Pinwheel.Collective.Flow.Marker
