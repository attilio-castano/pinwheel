import Pinwheel.Collective.FlowPeriodic

/-! Any nonempty list of sites can replace the one test site.
The last test can write on either outcome, without another instruction. -/
namespace Pinwheel.Collective.Flow.Periodic

open Duplex Screen Binary

variable {ι : Type} {g : List ι} {i j : ι} {x y m : Mask ι} {b : Bool}
  {l : List ι} {a d : Write ι} {us vs : List (Instr ι)} {s : State ι}

def probe (i : ι) : Instr ι := {atSite:=some i}

def testRest (j : ι) (l : List ι) := l.flatMap fun k => [probe k,probe j]

def branch (j : ι) (l : List ι) (a d : Write ι) :=
  testRest j l ++ [Instr.mk (some j) a d]

def decideWrite (x : Mask ι) (q : Bool) (a d : Write ι) : State ι :=
  ⟨(if q then a else d).apply x,q⟩

theorem seq : run s (us++vs) = run (run s us) vs := by
  exact List.foldl_append

theorem retain : ({} : Write ι).apply x = x := by
  funext i
  simp [Write.apply,plus,Binary.cut,nobody,everybody]

theorem ask_one :
    change (x,b) (probe i) = (x,!b || x i) := by
  simp [change,select,probe,retain]

theorem applied :
    change (x,b) ⟨some i,a,d⟩ = decideWrite x (!b || x i) a d := by
  rfl

theorem guard :
    run (x,b) (branch j l a d) = decideWrite x (!b || (j::l).any x) a d := by
  induction l generalizing b
  · simpa [branch,testRest,run] using (applied (b:=b) (x:=x) (i:=j) (a:=a) (d:=d))
  rename_i k l ih
  have t : branch j (k::l) a d = [probe k,probe j] ++ branch j l a d := by simp [branch,testRest]
  rw [t,seq,show run (x,b) [probe k,probe j] = (x,!(!b || x k) || x j) by simp [run,ask_one],ih]
  congr 1
  simp [List.any_cons]
  grind

theorem length : (branch j l a d).length = 2*l.length+1 := by
  simp [branch,testRest,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

def overwrite (m y : Mask ι) : Write ι :=
  ⟨opposite m,Binary.cut m y⟩

def assign (x m y : Mask ι) : Mask ι := fun i => if m i then y i else x i

def clearOf (g : List ι) (m : Mask ι) := ∀ i ∈ g, m i = false

theorem overwrite_ok : (overwrite m y).apply x = assign x m y := by
  funext i
  cases t : m i <;> simp [Write.apply,overwrite,assign,plus,Binary.cut,opposite,t]

theorem again {z : Mask ι} : assign (assign x m y) m z = assign x m z := by
  funext i
  cases t : m i <;> simp [assign,t]

theorem still (h : clearOf l m) : l.any (assign x m y) = l.any x := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact exists_congr fun i => and_congr_right fun u => by simp [assign,h i u]

def unlessAny (j : ι) (l : List ι) (w : Bool → Write ι) :=
  branch j l {} (w true) ++ branch j l {} (w false)

variable {w : Bool → Write ι} {r : List ι} {f : Bool → Bool → Mask ι}

def lookup (i : ι) (r : List ι) (j : ι) (l : List ι) (m : Mask ι) (f : Bool → Bool → Mask ι) :=
  branch i r (overwrite m (f true true)) (overwrite m (f false true)) ++
  unlessAny j l (fun b => overwrite m (f b false))

theorem choose : run (x,b) (unlessAny j l w) =
    (if (j::l).any x then x else (w b).apply x, b || (j::l).any x) := by
  rw [unlessAny,seq,guard]
  cases b <;> cases h : (j::l).any x <;> simp [h,decideWrite,guard,retain]

theorem feedback :
    let v := (i::r).any x
    let y := assign x m (f v true)
    run (x,true) (lookup i r j l m f) =
      (assign x m (f v ((j::l).any y)), v || (j::l).any y) := by
  dsimp only
  rw [lookup,seq,guard]
  have p : ∀ a, (if a then overwrite m (f true true) else overwrite m (f false true)) =
    overwrite m (f a true) := by intro a; cases a <;> rfl
  simp only [decideWrite,Bool.not_true,Bool.false_or,p,overwrite_ok,choose,again]
  cases (j::l).any (assign x m (f ((i::r).any x) true)) <;> rfl

theorem price : (lookup i r j l m f).length + 3 = 2*(i::r).length + 4*(j::l).length := by
  simp only [lookup,unlessAny,List.length_append,length,List.length_cons]
  omega

theorem lookup_ok (e : clearOf (j::l) m) :
    result x (lookup i r j l m f) =
      assign x m (f ((i::r).any x) ((j::l).any x)) := by
  simp only [result,feedback,still e]

theorem alias :
    let f := fun _ b => fun _ : Bool => b
    result nobody (lookup false [] true [] (solo true) f) true = true ∧
    f false false true = false := by
  decide +kernel

end Pinwheel.Collective.Flow.Periodic
