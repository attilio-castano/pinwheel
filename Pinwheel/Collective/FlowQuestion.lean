import Pinwheel.Collective.FlowProgram

/-! One question after a public history h. Each owner can test its
own value. A public zero tests membership in a product of sets. -/
namespace Pinwheel.Collective.Flow.Question

open Duplex

variable {I V : Type} {g : List I} {x : I → V} {n : Nat} {h : List Bool}

abbrev Plan (I V : Type) := List Bool → I → V → Bool

def ask (g : List I) (q : Plan I V) (x : I → V) (h : List Bool) :=
  g.any fun i => q h i (x i)

def path (g : List I) (q : Plan I V) (x : I → V) (h : List Bool) : Nat → List Bool
  | 0 => h
  | n+1 => path g q x (h ++ [ask g q x h]) n

def Heard (g : List I) (n : Nat) {Y : Type} (f : (I → V) → Y) :=
  ∃ (q : Plan I V) (read : List Bool → Y), ∀ x, read (path g q x [] n) = f x

def shift (q : Plan I V) (w : List Bool) : Plan I V := fun h => q (w ++ h)

variable {q : Plan I V}

theorem depth : (path g q x h n).length = h.length+n := by
  induction n generalizing h
  · simp [path]
  rename_i n ih
  simp [path,ih]
  omega

theorem advance (w : List Bool) :
    path g q x (w ++ h) n = w ++ path g (shift q w) x h n := by
  induction n generalizing h
  · rfl
  rename_i n ih
  rw [path,path,List.append_assoc,ih]
  rfl

theorem pulse : ask g q x h = true ↔ ∃ i ∈ g, q h i (x i) = true := by
  simp [ask]

structure Local (I V : Type) where
  offer : I → V → Offer
  keep : Pair
  listen : I → V → Pair

def send (u : Local I V) (x : I → V) : Action I :=
  ⟨fun i => u.offer i (x i),fun i => u.listen i (x i),u.keep⟩

abbrev Private (I V : Type) := I → V → Phase

def start (p : Private I V) (x : I → V) : States I := fun i => p i (x i)

def emit (p : Private I V) (u : Local I V) (s : Offer) :=
  fun i v => state (p i v) (u.offer i v) == s

def move (p : Private I V) (u : Local I V) (f : Pair) : Private I V :=
  fun i v => update (p i v) f u.keep (u.listen i v)

/-- Supply the two OR tests for the first slot, then specialize the
remaining questions using these two bits of public history. -/
def unroll (p : Private I V) : List (Local I V) → Plan I V
  | [], _ => fun _ _ => false
  | u::_, [] => emit p u .left
  | u::_, [_] => emit p u .right
  | u::w, a::b::r => unroll (move p u ⟨a,b⟩) w r

def flatten : List Pair → List Bool
  | [] => []
  | t::ts => t.left :: t.right :: flatten ts

def schedule (x : I → V) (w : List (Local I V)) := w.map (fun u => send u x)

variable {p : Private I V} {u : Local I V} {w : List (Local I V)}

theorem first_step :
    path g (unroll p (u::w)) x [] (n+2) =
      let f := vote g (send u x) (start p x)
      f.left :: f.right :: path g (unroll (move p u f) w) x [] n := by
  rw [path,path]
  let f := vote g (send u x) (start p x)
  change path g _ x ([f.left,f.right] ++ []) n = _
  rw [advance]
  rfl

theorem simulates :
    path g (unroll p w) x [] (2*w.length) =
      flatten (play g (start p x) (schedule x w)).words := by
  induction w generalizing p
  · rfl
  rename_i u w ih
  rw [List.length_cons,Nat.mul_succ,first_step]
  simp only [ih,schedule,List.map_cons,play,flatten]
  rfl

def pairs : List Bool → List Pair
  | a::b::r => ⟨a,b⟩ :: pairs r
  | _ => []

theorem roundtrip (l : List Pair) : pairs (flatten l) = l := by
  induction l <;> simp_all [flatten,pairs]

theorem transcript {Y : Type} (read : List Pair → Y) :
    Heard g (2*w.length) (fun x => read (play g (start p x) (schedule x w)).words) := by
  refine ⟨unroll p w,read ∘ pairs,fun x => ?_⟩
  rw [simulates,Function.comp_apply,roundtrip]

end Pinwheel.Collective.Flow.Question
