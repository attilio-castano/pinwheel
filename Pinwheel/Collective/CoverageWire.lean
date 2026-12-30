import Pinwheel.Collective.CoverageCode

/-! The public input is a nonempty list of groups of requests. A
provider supplies any subset. Any number of providers can overlap.
No participant needs the union to build their own packet. -/
namespace Pinwheel.Collective.Feedback.Coverage

open Choice (Question)

variable {α : Type} (x : List α) (xs : List (List α)) (f : α → Bool)

def send := packet (x.map f) (xs.map (List.map f))

def width (xs : List (List α)) := (xs.map List.length).sum

def combine (a b : α → Bool) := fun item => a item || b item

/-- Encoding is compatible with any partition of the supply.
Equal length makes this property compositional under append. -/
def Merges (w : (α → Bool) → List Bool) :=
  ∀ a b, (w a).length = (w b).length ∧ mask (w a) (w b) = w (combine a b)

theorem constant (w : List Bool) : Merges (α := α) (fun _ => w) := by
  exact fun _ _ => ⟨rfl,(Below.same _).2⟩

theorem Merges.thenDo {u v : (α → Bool) → List Bool} (a : Merges u) (b : Merges v) :
    Merges (fun f => u f ++ v f) := by
  intro i j
  obtain ⟨len,one⟩ := a i j
  obtain ⟨len',two⟩ := b i j
  unfold mask at *
  simp [List.zipWith_append len,one,two,len,len']

theorem singleTest (t : α) : Merges (fun f => test (f t)) := by
  intro a b
  dsimp only [combine]
  cases a t <;> cases b t <;> decide +kernel

theorem mergeScan : Merges (fun f => scan (x.map f)) := by
  induction x
  · exact constant []
  rename_i t ts ih
  exact (singleTest t).thenDo ih

theorem mergeGroup : Merges (fun f => group (x.map f)) := by
  exact (mergeScan x).thenDo (constant _)

theorem mergeTail : Merges (fun f => data (xs.map (List.map f))) := by
  induction xs
  · exact constant []
  rename_i t ts ih
  exact ((constant arm).thenDo (mergeGroup t)).thenDo ih

theorem composable : Merges (send x xs) := by
  exact ((constant init).thenDo (mergeGroup x)).thenDo (mergeTail xs)

variable (others : List (α → Bool))

def unionOf (t : α) := f t || others.any (· t)

def wire := Question.combine f others (send x xs)

def bitmap := (x::xs).map (fun grp => grp.all (unionOf f others))

theorem Merges.gather {w : (α → Bool) → List Bool} (m : Merges w) :
    Question.combine f others w = w (unionOf f others) := by
  induction others
  · simp [Question.combine,show unionOf f [] = f by funext t; simp [unionOf]]
  rename_i i is ih
  unfold Question.combine at *
  rw [List.foldr_cons,ih,(m _ _).2]
  congr 1
  funext t
  simp [combine,unionOf,Bool.or_left_comm]

theorem meet : wire x xs f others = send x xs (unionOf f others) := by
  exact (composable x xs).gather _ _

theorem distribution :
    results (x.map f :: xs.map (List.map f)) = (x::xs).map (fun grp => grp.all f) := by
  simp [results,List.map_map,Function.comp_def]

theorem volume : tests (x.map f :: xs.map (List.map f)) = width (x::xs) := by
  simp [width,tests,List.map_map,Function.comp_def]

theorem size :
    1 + (send x xs f).length + 3 = 3*width (x::xs) + 18*(xs.length+1) := by
  rw [send,length,volume,List.length_map]

theorem span :
    1 + (wire x xs f others).length + 3 = 3*width (x::xs) + 18*(xs.length+1) := by
  rw [meet,size]

theorem fitsWire : 1 + (wire x xs f others).length ≤ 65535 ↔
    width (x::xs) + 6*(xs.length+1) ≤ 21846 := by
  rw [meet,send,fits,volume,List.length_map]

end Pinwheel.Collective.Feedback.Coverage
