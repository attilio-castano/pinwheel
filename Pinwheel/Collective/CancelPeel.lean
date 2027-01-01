import Pinwheel.Collective.CancelFrontier

/-! The same counts that encode the whole rule also check the next cut. There are no changes to a stored count. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

variable {f : Request ι} {r d : Seen ι}

noncomputable def common (r : Seen ι) (x y z : ι) : Bool := by
  classical
  exact decide (x ≠ z ∧ y ≠ z ∧ virgin r x y z)

noncomputable def degree (xs : List ι) (r : Seen ι) (x y : ι) :=
  xs.countP (common r x y)

def peel (xs : List ι) (c : ι → ι → Nat) (r : Seen ι) (u : Action ι) :=
  ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ¬r x y → touched u x y → degree xs r x y = c x y

theorem common_iff :
    common r x y z = true ↔ x ≠ z ∧ y ≠ z ∧ virgin r x y z := by
  simp [common]

theorem frontier.subset [DecidableEq ι] (q : frontier xs w r)
    (a : x ∈ xs) (b : y ∈ xs) (ne : x ≠ y) (no : ¬r x y) :
    ∀ z ∈ xs, picks w x y z = true → common r x y z = true := by
  intro z c m
  obtain ⟨l,h,d⟩ := (marked _ _ _ _).mp m
  exact common_iff.mpr ⟨l,h,q x y z ⟨a,b,c,ne,l,h⟩ d no⟩

theorem frontier.degree [DecidableEq ι] (q : frontier xs w r) (a : x ∈ xs) (b : y ∈ xs)
    (ne : x ≠ y) (no : ¬r x y) : score w xs x y ≤ Cancel.degree xs r x y := by
  exact List.countP_mono_left (q.subset a b ne no)

theorem testCut [DecidableEq ι] (h : Small w xs) (q : frontier xs w r) :
    allowed xs (first w) r u ↔ peel xs (score w xs) r u := by
  rw [allowed_iff h]
  constructor
  · intro step x a y b ne no hit
    apply List.countP_congr
    intro z c
    refine ⟨?_,q.subset a b ne no z c⟩
    intro e
    obtain ⟨l,m,d⟩ := common_iff.mp e
    exact (marked _ _ _ _).mpr ⟨l,m,step x y z ⟨a,b,c,ne,l,m⟩ d hit⟩
  intro step x y z t e hit
  obtain ⟨a,b,c,d,l,m⟩ := t
  have k := step x a y b d e.1 hit
  have eq := recover (p:=common r x y) (q:=picks w x y) (Nat.le_of_eq k)
    (q.subset a b d e.1) z c (common_iff.mpr ⟨l,m,e⟩)
  exact ((marked _ _ _ _).mp eq).2.2

end Pinwheel.Collective.Cancel
