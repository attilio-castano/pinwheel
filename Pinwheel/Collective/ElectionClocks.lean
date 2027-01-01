import Pinwheel.Collective.ElectionReport

/-! One blank and an ordinary drain. Field data disappear from both private completion dates. -/
namespace Pinwheel.Collective.Election

open Inhibit Radix

variable {ι : Type} {i j : ι} {g : Group ι} {s r : States ι}
  {c : Round ι} {xs ys : List (Round ι)} {t n k : Nat}

def wire (xs : List (Round ι)) := xs.map packet ++ [reset]

def stopTime (t : Nat) (xs : List (Round ι)) := t + 12 * (xs.length+1)

def loss (g : Group ι) (xs : List (Round ι)) (i : ι) :=
  bits (score (keys xs) i ^^^ best g initial (keys xs))

def hasLost (g : Group ι) (xs : List (Round ι)) (i : ι) :=
  if score (keys xs) i = best g initial (keys xs) then 0 else 1

variable {b : Board k ι}

theorem count (xs : List (Round ι)) : active (wire xs) = xs.length := by
  have h : active (xs.map packet) = xs.length := by
    simp [active,List.countP_map,Function.comp_def,packet]
  unfold active at *
  simp [wire,List.countP_append,h,reset]

theorem clear (g : Group ι) (xs : List (Round ι)) :
    play g initial (wire xs) = { actual g initial xs with
      words := (actual g initial xs).words ++ [false], finish := initial } := by
  unfold wire actual
  rw [concat]
  simp only [chain,play,(quiet g _ reset rfl).1,(quiet g _ reset rfl).2.1]
  unfold plus creditR creditD listens
  simp only [(quiet g _ reset rfl).1]
  simp [initial,muted,reset]

theorem dates (v : Valid g initial xs) (hi : i ∈ g) :
    xs.length - (actual g initial xs).relayHits i = loss g xs i - hasLost g xs i ∧
    (actual g initial xs).detectorHits i = loss g xs i := by
  have h : Active g initial := ⟨i,hi,rfl⟩
  have e := preserve (aligned _ _) h v
  rw [e.relay i hi,e.detector i hi]
  have a := lost_price (xs:=keys xs) h hi rfl
  have u := xor_time (xs:=keys xs) h hi rfl
  have len : (keys xs).length = xs.length := by simp [keys]
  unfold loss hasLost
  omega

theorem physical (h : Active g initial) (v : Valid g initial xs)
    (sr : ∀ i ∈ g, Prepared (b.r i) relay t xs.length)
    (sd : ∀ i ∈ g, Prepared (b.d i) detector t xs.length)
    (linked : connect b g t (wire xs))
    (drainAt : Clear b g (stopTime t xs) xs.length) :
    observed b g t (xs.length+1) = report g initial xs ++ [false] ∧
    ∀ i ∈ g, fetched (b.r i) (stopTime t xs + (loss g xs i - hasLost g xs i)*4+4) ∧
      fetched (b.d i) (endTX (stopTime t xs) xs.length + (xs.length - loss g xs i)*12+4) := by
  have e := program (b:=b) (g:=g) (t:=t) (v:=wire xs) (w:=xs.map packet) rfl
  have len : (wire xs).length = xs.length+1 := by simp [wire]
  rw [count,len,clear] at e
  obtain ⟨_,x,y⟩ := e sr sd linked drainAt
  refine ⟨?_,?_⟩
  · exact x.trans (congrArg (· ++ [false]) (preserve (aligned _ _) h v).trace)
  · intro i hi
    rw [← (dates v hi).1,← (dates v hi).2]
    exact ⟨y.relays i hi,y.detectors i hi⟩

end Pinwheel.Collective.Election
