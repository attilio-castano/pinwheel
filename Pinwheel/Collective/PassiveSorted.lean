import Pinwheel.Collective.PassiveWitness

/-! Sort all witnesses by number of unmarked teams. The first
successful test names the exact count. Any decoder can be folded
into the answer field of each instruction. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
open Options (hits)
open Pooling (bit)
variable {z : Panel p q} {u : Trial p q} {f : Panel p q → A}
variable {w : Switches p} {c : Pattern p q} {s r : Nat → Prop}
variable {a' : Nat} {out : Nat → A} {ts : Rules p q A}
variable {x y : Choice p q} {l : List (Choice p q)} {value : A}

def Ordered (l : List (Choice p q)) := l.Pairwise fun x y => price x ≤ price y

noncomputable def entry (out : Nat → A) (x : Choice p q) : Trial p q × A :=
  (land (misses x),out (price x))

theorem sorted (p q : Nat) : ∃ l : List (Choice p q),
    Ordered l ∧ l.length = (q+1)^p ∧ ∀ x, x ∈ l := by
  obtain ⟨raw,_,len,all⟩ := (Pairs.fins (q+1)).arrows p
  let le (x y : Choice p q) := decide (price x ≤ price y)
  refine ⟨raw.mergeSort le,?_,by rw [List.length_mergeSort,len],
    fun x => (List.mergeSort_perm raw le).mem_iff.mpr (all x)⟩
  have total (x y) : (le x y || le y x) = true := by simp [le,Nat.le_total]
  have trans (x y z) : le x y = true → le y z = true → le x z = true := by
    simp only [le,decide_eq_true_eq]
    exact Nat.le_trans
  simpa [Ordered,le] using List.pairwise_mergeSort trans total raw

theorem Ordered.read (ok : Ordered l) (found : ∃ x ∈ l, land (misses x) z ∧ price x = count z)
    (v : A) (out : Nat → A) : listen v (l.map (entry out)) z = out (count z) := by
  induction l
  · simp at found
  rename_i x rest ih
  obtain ⟨head,tail⟩ := List.pairwise_cons.mp ok
  obtain ⟨y,mem,yes,eq⟩ := found
  rw [List.map_cons,entry,listen]
  by_cases go : land (misses x) z
  · rw [if_pos go]
    apply congrArg out
    apply Nat.le_antisymm _ (misses.bound go)
    rcases List.mem_cons.mp mem with rfl|h
    · omega
    exact Nat.le_trans (head y h) (Nat.le_of_eq eq)
  rw [if_neg go]
  exact ih tail ⟨y,(List.mem_cons.mp mem).resolve_left (fun e => go (e ▸ yes)),yes,eq⟩

theorem defaultLast (ts : Rules p q A) (u : Trial p q) (b : A) (z : Panel p q) :
    listen b (ts ++ [(u,b)]) z = listen b ts z := by
  induction ts
  · simp [listen]
  rename_i head rest ih
  obtain ⟨v,a⟩ := head
  simp [listen,ih]

theorem compile (p q : Nat) (out : Nat → A) :
    ∃ (ts : Rules p q A) (v : A), ts.length = (q+1)^p-1 ∧ (∀ t ∈ ts, High t.1) ∧
      ∀ z, listen v ts z = out (count z) := by
  obtain ⟨l,sorted,len,full⟩ := sorted p q
  have ne : l ≠ [] := List.ne_nil_of_mem (full (fun _ => 0))
  let final := l.getLast ne
  refine ⟨l.dropLast.map (entry out),out (price final),?_,?_,?_⟩
  · rw [List.length_map,List.length_dropLast,len]
  · intro t on
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp on
    exact ⟨misses x,rfl⟩
  intro z
  obtain ⟨x,yes,exactPrice⟩ := misses.exists z
  have best := sorted.read ⟨x,full x,yes,exactPrice⟩ (out (price final)) out
  rw [←List.dropLast_concat_getLast ne,List.map_append] at best
  rw [← defaultLast _ (land (misses final))]
  exact best

def CanRead (f : Panel p q → A) (k : Nat) :=
  ∃ (ts : Rules p q A) (v : A), ts.length ≤ k ∧ (∀ t ∈ ts, High t.1) ∧
    ∀ z, listen v ts z = f z

theorem exactPrice (out : Nat → A) (varies : Changes (p := p) (q := q) (out ∘ count)) :
    CanRead (p := p) (q := q) (out ∘ count) k ↔ (q+1)^p-1 ≤ k := by
  constructor
  · rintro ⟨ts,v,size,tests,ok⟩
    exact Nat.le_trans (direct tests varies ok) size
  intro room
  obtain ⟨ts,v,len,tests,ok⟩ := compile p q out
  exact ⟨ts,v,by omega,tests,ok⟩

theorem samePrice (p q k : Nat) :
    (CanRead (p := p) (q := q) count k ↔ (q+1)^p-1 ≤ k) ∧
    (CanRead (p := p) (q := q) parity k ↔ (q+1)^p-1 ≤ k) := by
  exact ⟨exactPrice id count.changes,exactPrice (fun n => n%2) parity.changes⟩

end Pinwheel.Collective.Passive
