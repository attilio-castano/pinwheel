import Pinwheel.Collective.FrontCarry
import Pinwheel.Collective.CatalanReport

/-! A common type for block composition across coordinate changes. -/
namespace Pinwheel.Collective.Front

open Synthesis

variable {k m h b i j l r z B : Int} {w f g : Map} {n t : Nat}

open Booking (width joint best)
open Catalan (Leg earliest Path Columns)
variable {u p x : Nat} {P Q R : Map} {rows : Fin p → Map}
  {trip : List (Fin p → Map)} {ds es : Columns p}

structure Transfer (u : Nat) (h : Int) (P Q f : Map) (ds : Columns p) : Prop where
  inside : ∀ i, 0 ≤ i → i < h → 0 ≤ f i ∧ f i < h
  play : ∀ (i : Int) (x : Nat) (z : Int), 0 ≤ i → i < h → (x : Int) = P i+z*width u →
    (best u (ds.map joint) x : Int) = Q (f i)+z*width u

def project (Q : Map) (rows : Fin p → Map) (j : Fin p) := Q ∘ rows j

noncomputable def Placement.block (src : Placement k h P) (Q w : Map) (n : Nat)
    (rows : Fin p → Map) := send k h (src.lane Q w n) n (project Q rows)

theorem Transfer.next (a : Transfer u h P Q f ds) (b : Transfer u h Q R g es) :
    Transfer u h P R (g ∘ f) (ds++es) := by
  constructor
  · intro i lo hi
    obtain ⟨x,y⟩ := a.inside i lo hi
    exact b.inside _ x y
  intro i x z lo hi phase
  obtain ⟨l,r⟩ := a.inside i lo hi
  rw [List.map_append,Booking.append]
  exact b.play _ _ _ l r (a.play _ _ _ lo hi phase)

theorem Placement.group (dst : Placement k h Q) (a : Leg h B rows) :
    Best h (Q ∘ earliest h B rows) (project Q rows) := by
  intro i lo hi
  obtain ⟨⟨v,eq⟩,win⟩ := a.best lo hi
  refine ⟨⟨v,?_⟩,fun j => dst.mono (win j)⟩
  simp [project,eq]

theorem Placement.cost (src : Placement k h P) (Q w n) (rows : Fin p → Map) :
    (src.block Q w n rows).length = n := by
  simp [Placement.block,send]

theorem Placement.transfer (src : Placement (width u) h P) (dst : Placement (width u) h Q)
    (ok : Room P Q (even (width u)) n) (speed : Speed h B P Q n) (a : Leg h B rows) :
    Transfer u h P Q (earliest h B rows) (src.block Q (even (width u)) n rows) := by
  have cal := even.calendar (k := width u) (by have := src.size; have := src.labels; omega)
  constructor
  · intro i lo hi
    have := a.result.delay i lo hi; omega
  intro i x z lo hi phase
  rw [← src.start ok i] at phase
  exact (src.lines dst cal n).booking (src.target dst cal ok speed a.result) (dst.group a) lo hi phase

inductive Plan (u : Nat) (h : Int) :
    Map → Map → List (Fin p → Map) → Columns p → Prop
  | empty (P : Map) : Plan u h P P [] []
  | cons {P Q R : Map} {B : Int} {rows : Fin p → Map}
      {trip : List (Fin p → Map)} {ds es : Columns p}
      (a : Leg h B rows) (first : Transfer u h P Q (earliest h B rows) ds) :
      Plan u h Q R trip es → Plan u h P R (rows::trip) (ds++es)

def Wins (h : Int) (trip : List (Fin p → Map)) (i j : Int) :=
  0 ≤ j ∧ j < h ∧ Path h trip i j ∧ ∀ a y, i ≤ a → a < h → Path h trip a y → j ≤ y

theorem Plan.optimal (a : Plan u h P Q trip ds) (lo : 0 ≤ i) (hi : i < h)
    (phase : (x : Int) = P i+z*width u) :
    ∃ j, Wins h trip i j ∧ (best u (ds.map joint) x : Int) = Q j+z*width u := by
  induction a generalizing i x
  · refine ⟨i,⟨lo,hi,.done _,?_⟩,phase⟩
    intro a y le _ path; cases path; omega
  rename_i P Q R B rows trip ds es leg first tail ih
  obtain ⟨l,r⟩ := first.inside i lo hi
  obtain ⟨j,⟨jl,jr,reached,win⟩,pos⟩ := ih l r (first.play _ _ _ lo hi phase)
  rw [List.map_append,Booking.append]
  refine ⟨j,⟨jl,jr,?_,?_⟩,pos⟩
  · obtain ⟨v,eq⟩ := (leg.best lo hi).1
    apply Path.leg (t := i) v (by omega) hi
    rw [eq]; exact reached
  intro a y start _ path
  cases path
  rename_i t v valid le later
  have := (leg.best lo hi).2 v
  have := (leg.offers v).fifo i t lo (by omega) valid
  have := (leg.offers v).delay t (by omega) valid
  exact win _ _ (by omega) (by omega) later

theorem Plan.split (plan : Plan u h P Q trip ds) (l : Nat) :
    ∃ mid left right, ds = left ++ right ∧
      Plan u h P mid (trip.take l) left ∧ Plan u h mid Q (trip.drop l) right := by
  induction plan generalizing l
  · exact ⟨_,[],[],rfl,by simp; exact .empty _,by simp; exact .empty _⟩
  rename_i P Q R B rows trip ds es a first _ ih
  cases l
  · exact ⟨_,[],_,List.nil_append _ |>.symm,.empty _,.cons a first ‹_›⟩
  rename_i l
  obtain ⟨mid,left,right,cut,front,back⟩ := ih l
  refine ⟨_,_,_,?_,.cons a first front,back⟩
  rw [cut,List.append_assoc]

open Program.StreamingReady Cycle Pipeline
open Catalan (recover listen prefixAnswer)

variable {v e D A a start L cap : Nat} {S T : Program}
  {lo hi : Fin 256} {c : Profile} {guard : Execution v S}
  {senders : Fin p → Execution e T} {book : ∀ k, Ledger (senders k)}
  {bits : Fin p → List Bool} {lag : Fin p → Nat → Nat}

theorem Plan.prefix (net : Booking.Network u D A a t start L x cap lo hi c guard
    ds senders book bits lag) {block rest : Columns p} (plan : Plan u h P Q trip block)
    (first : ds = block ++ rest) (who : Fin p)
    (startLo : 0 ≤ i) (startHi : i < h) (phase : (x : Int) = P i+z*width u) :
    let value := recover u x (listen (book who) u L t (Span.size (Booking.port lo hi))) block.length
    ∃ j, Wins h trip i j ∧ (value : Int) = Q j+z*width u := by
  have le : block.length ≤ ds.length := by simp [first]
  dsimp only
  rw [prefixAnswer net _ _ le,first,List.map_append,
    ← List.length_map (f := joint) (as := block),List.take_left]
  exact plan.optimal startLo startHi phase

end Pinwheel.Collective.Front
