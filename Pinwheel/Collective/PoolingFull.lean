import Pinwheel.Collective.PoolingLabels
import Pinwheel.Collective.MeetingOrbit

/-! At the binary optimum every family of relabelled tests
uses every coordinate. A coordinate is needed for a demand
if it ever goes high on an unadorned path. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}
variable {u v : Key n k m} {l : I} {two : 2 ≤ k}
variable {f : Fin n → Fin k → Fin k} {j : Fin n} {c : Fin k}

structure Tight (e : Plan n k m → I → Nat) : Prop where
  size : Few (fun _ : I => True) (n*k*(m+1))
  cap : Levels e 2
  emb : Embeds e incl

def Uses (e : Plan n k m → I → Nat) (u : Key n k m) (x : Plan n k m) (l : I) :=
  e (deny u) l = 0 ∧ e x l = 1

def Taken (e : Plan n k m → I → Nat) (l : I) :=
  ∃ p : Fin n → Fin k, e (atom p m) l = 1

theorem Tight.find (w : Tight e) (on : has x u) : ∃ l, Uses e u x l := by
  have no : ¬incl x (deny u) := fun h => excluded.mp h on
  obtain ⟨l,out⟩ := not_forall.mp (fun le => no ((w.emb _ _).mpr le))
  have := w.cap x l
  exact ⟨l,by unfold Uses; omega⟩

theorem Tight.need (w : Tight e) (off : e (deny u) l = 0) (on : e x l = 1) : has x u := by
  apply byContradiction
  intro no
  have := (w.emb _ _).mp (excluded.mpr no) l
  omega

theorem Tight.assign (w : Tight e) (two : 2 ≤ k) (h : Mirrors f) :
    ∃ g : Key n k m → I, Function.Injective g ∧ Function.Surjective g ∧
      ∀ u, Uses e u (trial two f u) (g u) := by
  obtain ⟨g,hit⟩ := axiomOfChoice (fun u => w.find (h.hit two u))
  have inj : Function.Injective g := by
    intro u v eq
    have both := hit u
    rw [eq] at both
    exact h.unique (w.need (hit v).1 both.2) (w.need both.1 (hit v).2)
  refine ⟨g,inj,?_,hit⟩
  obtain ⟨a,uniq,rfl',_⟩ := keys n k m
  obtain ⟨b,lim,all⟩ := w.size
  exact Meeting.onto uniq (fun y => all y trivial) (by omega) inj

theorem Tight.charge (w : Tight e) (paid : Taken e l) (two : 2 ≤ k) (h : Mirrors f) :
    ∃ j c, e (atom (via two f j c) m) l = 1 := by
  obtain ⟨g,_,all,pay⟩ := w.assign two h
  obtain ⟨⟨j,c,_|a⟩,rfl⟩ := all l
  · exact ⟨j,c,(pay (j,c,none)).2⟩
  obtain ⟨p,on⟩ := paid
  exact False.elim (atom.off p (w.need (pay _).1 on))

theorem Tight.apart (w : Tight e) (three : 3 ≤ k) (paid : Taken e l)
    (p : e (deny (i,b,none)) l = 0) (q : e (deny (j,c,none)) l = 0) : j.val ≤ i.val := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨g,h,miss⟩ := avoid three lt b c
  obtain ⟨s,a,on⟩ := w.charge paid (by omega) h
  exact miss s a ((atom.ask _).mp (w.need p on)) ((atom.ask _).mp (w.need q on))

theorem Tight.single (w : Tight e) (three : 3 ≤ k) (paid : Taken e l)
    (p : e (deny (i,b,none)) l = 0) (q : e (deny v) l = 0) :
    (i,b,none) = v := by
  rcases v with ⟨j,c,_|a⟩
  · have eq := Fin.ext (Nat.le_antisymm (w.apart three paid q p) (w.apart three paid p q))
    subst j
    obtain ⟨s,on⟩ := paid
    have bob : s i = b := (atom.ask _).mp (w.need p on)
    have carol : s i = c := (atom.ask _).mp (w.need q on)
    rw [←bob,←carol]
  obtain ⟨s,on⟩ := paid
  exact False.elim (atom.off s (w.need q on))

end Pinwheel.Collective.Pooling
