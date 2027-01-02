import Pinwheel.Collective.HallVisible

/-! A prefix maps forward supply to the cut and an arbitrary return value
back to local marks. A suffix can be substituted by its signature. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}
variable {mark tag : List Bool} {upper : Bool} {v : Nat}
variable {s r l t h : Nat} {u : Job} {js : List Job}

inductive Prefix (upper : Bool) (n : Nat) :
    Allocation.Stream → List Job → Allocation.Stream → Nat → List Bool → Nat → Prop
  | nil (x : Allocation.Stream) (s : Nat) : Prefix upper n x [] x s [] s
  | step {x y : Allocation.Stream} {u : Job} {js : List Job} {mark : List Bool} {j s r : Nat} :
      0 < u.units →
      At ((u.bid n).ask x) (rank upper u.units) j →
      Prefix upper n ((u.bid n).out x) js y s mark r →
      Prefix upper n x (u::js) y s (decide (n-j ≤ r)::mark) (hold (n-j) (n-u.start) r)

theorem Prefix.substitute (a : Prefix upper n x js y s mark r)
    (eq : Same upper n y s t) :
    ∃ l, Prefix upper n x js y t mark l ∧ Same upper n x r l := by
  induction a
  · exact ⟨_,.nil _ _,eq⟩
  rename_i x y u js mark j s r pos event _ ih
  obtain ⟨l,root,e⟩ := ih eq
  simp only [e.answer pos event]
  exact ⟨_,.step pos event root,e.pull pos event⟩

theorem Prefix.unique (a : Prefix upper n x js y s mark r)
    (b : Prefix upper n x js z s tag l) : y = z ∧ mark = tag ∧ r = l := by
  induction a generalizing z tag l
  · cases b
    exact ⟨rfl,rfl,rfl⟩
  rename_i x y u js mark j s r pos event rest ih
  cases b
  rename_i k tag l _ ev more
  obtain ⟨rfl,rfl,rfl⟩ := ih more
  rw [event.unique ev]
  exact ⟨rfl,rfl,rfl⟩

theorem Prefix.congr (a : Prefix upper n x js y s mark r)
    (b : Prefix upper n x js y t tag l) (eq : Same upper n y s t) : mark = tag := by
  obtain ⟨_,new,_⟩ := a.substitute eq
  exact (new.unique b).2.1

theorem Prefix.compose {ts : List Nat} {later : List Job}
    (a : Prefix upper n x js y (head ts) mark r) (b : Return upper n y later ts) :
    ∃ time, Return upper n x (js++later) time ∧ head time = r ∧
      read n (js++later) time = mark ++ read n later ts := by
  generalize hs : head ts = s at a
  induction a
  · exact ⟨_,b,hs,rfl⟩
  rename_i x y u js mark j s r pos event rest ih
  obtain ⟨time,p,e,ans⟩ := ih b hs
  have fit : n-j ≤ n-u.start := by
    have := event.1.2
    simp only [Job.bid] at this
    omega
  refine ⟨_,.step event p,?_,?_⟩
  · exact congrArg (hold (n-j) (n-u.start)) e
  simp only [List.cons_append,read,ans,hold.read fit,e]

end Pinwheel.Collective.Hall
