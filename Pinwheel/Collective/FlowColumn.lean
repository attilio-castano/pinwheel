import Pinwheel.Collective.FlowPlace

/-! Events in columns. A site may write to its own register,
provided that the assigned position is at least its last offer index. -/
namespace Pinwheel.Collective.Flow.Place

open Duplex
open Screen (everybody enroll)
open Horizon (Address side pos reading snapshot panel listen choice retain active Aligned)

variable {ι : Type} {t : Nat} {g : List ι} {f : ι → Address t}
  {v : ι → Offer} {l m : List (ι → Offer)} {i : ι} {k j : Nat}

def raw : List (ι → Offer) → List (Action ι)
  | [] => []
  | v::l => ⟨v,fun _ => empty,retain (!l.isEmpty)⟩ :: raw l

def send (f : ι → Address t) (l : List (ι → Offer)) := put (panel f) 0 (raw l)

def Timely (f : ι → Address t) (l : List (ι → Offer)) :=
  ∀ j (h : j < l.length), ∀ i, pos (f i) < j → l[j] i = .silent

def Ended (g : List ι) (l : List (ι → Offer)) :=
  ∀ j (h : j < l.length), j+1 = l.length → (choice g everybody l[j]).right = false

theorem raw_length : (raw l).length = l.length := by
  induction l
  · rfl
  rename_i v l ih
  rw [raw,List.length_cons,List.length_cons,ih]

theorem column (h : j < l.length) :
    let a := (raw l)[j]'(by rwa [raw_length])
    a.offer = l[j] ∧ a.drop i = empty := by
  induction l generalizing j
  · simp at h
  rename_i v l ih
  cases j
  · exact ⟨rfl,rfl⟩
  rename_i j
  exact ih (by simpa using h)

theorem Timely.fits (h : Timely f l) :
    Fits (raw l) (put (panel f) 0 (raw l)) := by
  apply deadline (fun i => pos (f i))
  · intro j m i e
    rw [raw_length] at m
    rw [(column (i:=i) m).1]
    exact h j m i (by simpa using e)
  intro j m i e
  rw [raw_length] at m
  rw [(column (i:=i) m).2]
  unfold panel
  generalize 0+j = z at *
  cases side (f i) <;> simp [listen,empty,Nat.ne_of_gt e,Nat.not_lt_of_ge (Nat.le_of_lt e)]

theorem raw_votes :
    (play g initial (raw l)).words = l.map (choice g everybody) := by
  induction l
  · rfl
  rename_i v l ih
  let a : Action ι := ⟨v,fun _ => empty,retain (!l.isEmpty)⟩
  have e : next g a initial = initial := by
    funext i
    simp [a,next,initial,update,empty]
  rw [raw,play,List.map_cons]
  change vote g a initial :: (play g (next g a initial) (raw l)).words = _
  rw [e,ih]
  rfl

theorem Ended.tail (h : Ended g (v::l)) : Ended g l := by
  intro j m e
  exact h (j+1) (by simpa using m) (by simp [e])

theorem Ended.aligned (h : Ended g l) : Aligned (raw l) (play g initial (raw l)).words := by
  rw [raw_votes]
  induction l
  · trivial
  rename_i v l ih
  rw [raw,List.map_cons,Aligned,List.isEmpty_map]
  refine ⟨rfl,?_,ih h.tail⟩
  cases l
  · have a : (choice g everybody v).right = false := h 0 (by simp) rfl
    generalize choice g everybody v = x at *
    cases x
    simp_all [active]
  cases choice g everybody v <;> simp [active]

theorem Timely.register (h : Timely f l) (a : Ended g l) :
    Moves g (forget initial) (send f l)
      (enroll (fun i => reading t (snapshot (l.map (choice g everybody))) (f i))) := by
  have p := h.fits.monitor a.aligned
  rwa [raw_votes] at p

theorem words (h : Timely f l) :
    (play g initial (send f l)).words = l.map (choice g everybody) := by
  exact (h.fits.place.1.symm).trans raw_votes

theorem size : (send f l).length = l.length := by
  rw [send,duration,raw_length]

theorem stable (h : l.length = m.length) :
    Horizon.controls i (send f l) = Horizon.controls i (send f m) := by
  unfold send
  generalize 0 = k
  induction l generalizing m k
  · cases m <;> simp_all [raw,put]
  rename_i v l ih
  cases m
  · simp at h
  rename_i u m
  have x : l.length = m.length := by simpa using h
  have e : l.isEmpty = m.isEmpty := by cases l <;> cases m <;> simp_all
  rw [raw,raw,put,put,Horizon.controls,Horizon.controls,List.map_cons,List.map_cons,
    ←Horizon.controls,←Horizon.controls,e,ih x]

end Pinwheel.Collective.Flow.Place
