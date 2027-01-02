import Pinwheel.Collective.FlowMetersSeal

/-! When an earlier job touches no ready site, its two masks become fixed up to exchange. -/
namespace Pinwheel.Collective.Flow.Counters

open Duplex
open Cover (yesA yesB exclusive)

variable {ι α : Type} {g : List ι} {p q : States ι} {i : ι}
    {s t : Phase} {a b : Pair} {w v : List Pair}
variable {j r : Test ι Bool} {l : List (Test ι Bool)} {k : Bool}

def Owes (k : Bool) (l : List (Test ι Bool)) (w v : List Pair) :=
  ∀ i, observe i l w = (i == k).toNat + observe i l v

/-- An earlier untouched job can absorb one unit of count in either counter. -/
structure Strong (g : List ι) (p : States ι) (l : List (Test ι Bool)) : Prop where
  basic : Solves g p l
  extra : ∀ ⦃w v k⦄, List.length w = l.length → List.length v = l.length →
    Closed w → Closed v → Owes k l w v → Same g p l w v → alone w → alone v

def FullPair (j : Test ι Bool) :=
  (j.mask false = yesA ∧ j.mask true = yesB) ∨
  (j.mask false = yesB ∧ j.mask true = yesA)

theorem omitted {m : Pair} (h : exclusive a) (n : m ≠ a) :
    meets m a = meets m empty := by
  rcases m with ⟨x,y⟩; rcases a with ⟨u,v⟩
  cases x <;> cases y <;> cases u <;> cases v <;>
    first | rfl | contradiction | exact False.elim (n rfl)

theorem needed (h : Solves g p (j::r::l)) (e : ¬sees g p j a) (x : exclusive a) :
    ∃ i, j.mask i = a := by
  apply Classical.byContradiction
  intro n
  have v := h (w:=a::List.replicate (l.length+1) yesB)
    (v:=empty::List.replicate (l.length+1) yesB) (by simp) (by simp)
    (fun i => by rw [observe,observe,omitted x (show j.mask i ≠ a from fun b => n ⟨i,b⟩)])
    (missing e (by simp) (end_B _)) (alone_cons.mpr ⟨x,legal_B _⟩)
  exact (alone_cons.mp v).1 rfl

theorem obligated (h : Solves g p (j::r::l)) (e : NoHit g p j) : FullPair j := by
  obtain ⟨i,x⟩ := needed h e.1 yes_a
  obtain ⟨u,y⟩ := needed h e.2 yes_b
  cases i <;> cases u <;> grind [FullPair,yesA,yesB]

theorem FullPair.good (x : FullPair j) : exclusive (j.mask k) := by
  cases k <;> grind [FullPair,exclusive,yesA,yesB]

theorem FullPair.absorb (x : FullPair j) (i : Bool) :
    (meets (j.mask i) (j.mask (!k))).toNat + (i == k).toNat =
      (meets (j.mask i) full).toNat := by
  rcases x with ⟨a,b⟩ | ⟨a,b⟩ <;> cases i <;> cases k <;>
    simp [a,b,meets,yesA,yesB,full]

theorem strengthen (h : Solves g p (j::r::l)) (e : NoHit g p j) :
    Strong g (change p j yesB) (r::l) := by
  refine ⟨h.tail yes_b,?_⟩
  intro w v k a b c d y z t
  have x := obligated h e
  have bad := h (w:=j.mask (!k)::w) (v:=full::v) (by simp [a]) (by simp [b])
    (fun i => by rw [observe,observe,y i,←Nat.add_assoc,x.absorb])
    (e.hide a b c d z) (alone_cons.mpr ⟨x.good,t⟩)
  exact False.elim ((alone_cons.mp bad).1 rfl)

theorem Strong.tail (h : Strong g p (j::l)) (e : exclusive a) :
    Strong g (change p j a) l := by
  refine ⟨h.basic.tail e,?_⟩
  intro w v k b c d y z t f
  have u := h.extra (w:=a::w) (v:=a::v) (k:=k) (by simp [b]) (by simp [c]) d.cons y.cons
    (fun i => by rw [observe,observe,z i]; omega) t.step (alone_cons.mpr ⟨e,f⟩)
  exact (alone_cons.mp u).2

end Pinwheel.Collective.Flow.Counters
