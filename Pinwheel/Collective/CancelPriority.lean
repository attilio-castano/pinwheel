import Pinwheel.Collective.CancelMask
import Pinwheel.Collective.CancelList

/-! A prefix need only respect triangles contained in the edges already processed. Adding the cheapest remaining pair preserves the comparison. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}
  {es : List (ι × ι)} {rho : ι → ι → Nat}

def names (a b x y : ι) := x = a ∧ y = b ∨ x = b ∧ y = a

def respects (xs : List ι) (rho : ι → ι → Nat) (es : List (ι × ι)) (w : List (Action ι)) :=
  ∀ x y z, Triple xs x y z → hasEdge es x y → hasEdge es x z → hasEdge es y z →
    sooner rho x y z → first w x y z

variable [DecidableEq ι]

def single (x y : ι) := Handshake.duel (Handshake.ends x y)

theorem contact (ne : a ≠ b) :
    conflict (single a b) x y = true ↔ names a b x y := by
  simp only [conflict,single,Bool.or_eq_true,interaction ne,names]
  grind

omit [DecidableEq ι] in
theorem later (s : symmetric rho) (h : sorted rho ((a,b)::es))
    (e : hasEdge ((a,b)::es) x y) (lt : rho x y < rho i j) : ¬names a b i j := by
  have le := h.head s e
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · omega
  have := s i j
  omega

theorem respects.prepend (h : respects xs rho es w) (ne : a ≠ b)
    (s : symmetric rho) (sort : sorted rho ((a,b)::es)) :
    respects xs rho ((a,b)::es) (single a b::w) := by
  intro x y z d xy xz yz prior
  have l := later s sort xy prior.1
  have r := later s sort xy prior.2
  have a₁ : hasEdge es x z := (add_edge.mp xz).resolve_left l
  have b₁ : hasEdge es y z := (add_edge.mp yz).resolve_left r
  simp only [first,time,contact ne,l,r,↓reduceIte]
  split
  · exact ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
  rename_i no
  have e := h x y z d ((add_edge.mp xy).resolve_left (mt (contact ne).mpr no)) a₁ b₁ prior
  exact ⟨Nat.succ_lt_succ e.1,Nat.succ_lt_succ e.2⟩

omit [DecidableEq ι] in
theorem time_append (w v : List (Action ι)) (x y : ι) :
    time (w++v) x y = if time w x y < w.length then time w x y else w.length+time v x y := by
  induction w
  · simp [time]
  rename_i u w ih
  simp only [List.cons_append,time,ih,List.length_cons]
  split <;> split <;> try omega
  all_goals split <;> omega

omit [DecidableEq ι] in
theorem respects.finish (h : respects xs rho es w) (all : complete xs es)
    (cover : fullSet (w++[u]) xs) (d : Triple xs x y z) (a : sooner rho x y z) :
    first (w++[u]) x y z := by
  obtain ⟨i,j,k,xy,xz,yz⟩ := d
  have p := h x y z ⟨i,j,k,xy,xz,yz⟩ (all _ i _ j xy) (all _ i _ k xz) (all _ j _ k yz) a
  have e (i j : ι) (a : i ∈ xs) (b : j ∈ xs) (ne : i ≠ j) :
      time (w++[u]) i j = time w i j := by
    have hi := cover _ a _ b ne
    rw [time_append,List.length_append] at hi
    rw [time_append]
    simp only [List.length_singleton] at hi
    have := time_le w i j
    by_cases lt : time w i j < w.length
    · exact if_pos lt
    rw [if_neg lt] at hi ⊢
    omega
  rw [first,e x y i j xy,e x z i k xz,e y z j k yz]
  exact p

end Pinwheel.Collective.Cancel
