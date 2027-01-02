import Pinwheel.Collective.FlowMetersBoundary

/-! Every change of direction needs two different witnesses. One single-time listener per side suffices. -/
namespace Pinwheel.Collective.Flow.Bank

open Duplex
open Cover (yesA yesB exclusive)

variable {ι α : Type} {g : List ι} {p q : States ι} {i : ι}
    {s t : Phase} {a b : Pair} {w v : List Pair}
open Counters (Test alone yes_a yes_b alone_cons log)
variable {j r : Test ι Empty} {l : List (Test ι Empty)}
variable {u r' : List (Test ι Empty)} {k : ι}

theorem drop [DecidableEq ι] (h : Boundaries g (j::l))
    (x : (j.drop i).left = true) (b : noA i l)
    (y : j.drop k = yesB) (c : noB k l) :
    Boundaries ((g.erase i).erase k) l := by
  rintro u m t rfl
  obtain ⟨⟨a,e,f,d,r⟩,⟨v,o,p,q,z⟩⟩ := h (u:=j::u) (j:=m) rfl
  have w : a ≠ i := by rintro rfl; have u := b m (by simp); rw [d] at u; contradiction
  have n : a ≠ k := by rintro rfl; have u := f j List.mem_cons_self; rw [y] at u; contradiction
  have m1 : v ≠ i := by rintro rfl; have u := p j List.mem_cons_self; rw [x] at u; contradiction
  have m2 : v ≠ k := by rintro rfl; have u := c m (by simp); rw [q] at u; contradiction
  exact ⟨⟨a,(List.mem_erase_of_ne n).mpr ((List.mem_erase_of_ne w).mpr e),
    fun s r => f s (List.mem_cons_of_mem _ r),d,r⟩,
    ⟨v,(List.mem_erase_of_ne m2).mpr ((List.mem_erase_of_ne m1).mpr o),
    fun s r => p s (List.mem_cons_of_mem _ r),q,z⟩⟩

theorem count (h : Boundaries g l) : 2*l.length ≤ g.length := by
  classical
  induction l generalizing g
  · simp
  rename_i j l ih
  obtain ⟨⟨i,m,_,x,b⟩,⟨k,e,_,y,c⟩⟩ := h (u:=[]) (j:=j) rfl
  have n : k ≠ i := by rintro rfl; rw [y] at x; contradiction
  have t := (List.mem_erase_of_ne n).mpr e
  have r := ih (drop h x b y c)
  have v := List.length_pos_of_mem t
  rw [List.length_erase_of_mem t,List.length_erase_of_mem m] at r
  rw [List.length_erase_of_mem m] at v
  simp only [List.length_cons]; omega

theorem bound (h : Solves g l) : 2*l.length ≤ g.length := by
  exact count (necessary h)

variable [DecidableEq ι] {d : Bool} {r0 : List ι}

def sites (r : List ι) := (r.map (·,false)) ++ (r.map (·,true))
def wire (d : Bool) (a : Pair) := if d then a.right else a.left
def split (i : ι) : Test (ι × Bool) Empty :=
  ⟨Empty.elim,fun (k,d) => if k = i then ⟨!d,d⟩ else empty⟩
def stored (i : ι) (d : Bool) (r : List ι) (w : List Pair) :=
  off (lastAt (i,d) .live (r.map split) w)

theorem size : (sites g).length = 2 * (g.map split).length := by
  simp [sites,Nat.two_mul]

theorem hit :
    stored i d (k::g) (a::w) = ((decide (i = k) && wire d a) || stored i d g w) := by
  simp only [stored,lastAt,List.map_cons,Counters.records,Cover.cons,Cover.answers]
  have t : Cover.hit (Counters.row (split k) a) (i,d) = (decide (i = k) && wire d a) := by
    rcases a with ⟨x,y⟩
    by_cases e : i = k <;> cases d <;> cases x <;> cases y <;>
    simp only [Cover.hit,Cover.advance,Counters.row,split,e,ite_true,ite_false,decide_true,decide_false] <;> rfl
  rw [Cover.advance_spent,t]
  rfl

theorem absent (m : i ∉ g) : stored i d g w = false := by
  induction g generalizing w
  · rfl
  rename_i k g ih
  cases w
  · rfl
  simp at m
  simp [hit,m.1,ih m.2]

theorem recover (n : g.Nodup) (e : w.length = g.length) (f : v.length = g.length)
    (h : ∀ i ∈ g, ∀ d, stored i d g w = stored i d g v) : w = v := by
  induction g generalizing w v
  · simp at e f; rw [e,f]
  rename_i i g ih
  cases w <;> cases v <;> simp at e f
  rename_i a w b v
  obtain ⟨m,n⟩ := List.nodup_cons.mp n
  have z (d : Bool) : wire d a = wire d b := by
    simpa [hit,absent m] using h i List.mem_cons_self d
  have u : a = b := by
    have x : a.left = b.left := z false
    have y : a.right = b.right := z true
    cases a; cases b; simp_all
  rw [u]; congr 1
  apply ih n e f
  intro j t d
  have jn : j ≠ i := by rintro rfl; contradiction
  simpa [hit,jn] using h j (List.mem_cons_of_mem _ t) d

theorem sufficient (n : g.Nodup) : Solves (sites g) (g.map split) := by
  intro w v e f h y
  simp at e f
  have k : w = v := by
    apply recover n e f
    intro i m d
    exact congrArg off (h (i,d) (by cases d <;> simp [sites,m]))
  exact k ▸ y

end Pinwheel.Collective.Flow.Bank
