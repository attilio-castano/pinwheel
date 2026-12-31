import Pinwheel.Collective.FiveBundles

/-! Only panels that can return are needed. Check their labels
against the atlas on every edge that could end in a return. -/
namespace Pinwheel.Collective.Five

open Colors

/-- Zero is reserved for a panel with no return path. The first
returning label is one. A record stores one six-bit destination and
three bits for the E total over the panel. -/
structure Machine where
  n : Nat
  labels : Nat
  cells : Nat
  floors : Nat

namespace Machine

variable (p : Machine)

def label (i : Nat) := (p.labels >>> (6*i)) % 64
def record (i : Nat) (s : Bool) := p.cells >>> (9*(2*i+s.toNat))
def next (i : Nat) (s : Bool) := p.record i s % 64
def bill (i : Nat) (s : Bool) := (p.record i s >>> 6) % 8

/-- Floor zero indicates no ordered path back to the initial pair.
Code four means the signed lower bound is zero. -/
def bound (i j : Nat) := (p.floors >>> (4*((p.n+1)*i+j))) % 16

end Machine

open Feedback Feedback.Index Feedback.Rate

variable {p : Machine} {k i j c d : Nat} {s t : Bool} {r : Atlas}
variable {xs : Panel} {v w : List Bool}

def Matches (p : Machine) (r : Atlas) :=
  ∀ h : Fin r.n, let i := h.val
    (p.label i ≤ p.n) ∧
    ((r.row i).isPerm wide → p.label i = 1) ∧
    ∀ b : Bool, (action [b] (r.row i)).Nodup → p.label (r.target i b) ≠ 0 →
      p.label i ≠ 0 ∧ p.next (p.label i) b = p.label (r.target i b) ∧
      p.bill (p.label i) b = total true (r.row i) [b]

inductive Path (p : Machine) : Nat → List Bool → Nat → Prop
  | stop : Path p 1 [] 0
  | step {i : Nat} {s : Bool} {w : List Bool} {c : Nat} :
      0 < i → i ≤ p.n → Path p (p.next i s) w c →
      Path p i (s::w) (p.bill i s+c)

theorem Path.pos (h : Path p i w c) : 0 < i := by
  cases h
  · decide
  assumption

theorem Path.le (one : 0 < p.n) (h : Path p i w c) : i ≤ p.n := by
  cases h
  · exact one
  assumption

theorem lift (ok : r.Verified) (fit : Matches p r)
    (key : OrderPrice.Key r xs i) (ret : (action w xs).Perm wide) :
    Path p (p.label i) w (total true xs w) := by
  induction w generalizing xs i
  · have eq : (r.row i).Perm wide := key.2.symm.trans (by simpa [action,show arrive [] = id by rfl] using ret)
    have root := (fit ⟨i,key.1⟩).2.1 (List.isPerm_iff.mpr eq)
    rw [root,show total true xs [] = 0 by simp [total,Weight.bill,List.map_const',List.sum_replicate_nat]]
    exact .stop
  rename_i b w ih
  rw [show b::w = [b]++w from rfl] at ret ⊢
  have nd : (action ([b]++w) xs).Nodup := ret.symm.nodup (by decide : wide.Nodup)
  have live := survive nd
  have image := key.2.map (arrive [b])
  have real : (action [b] (r.row i)).Nodup := image.nodup live
  have g := ok ⟨i,key.1⟩ b
  simp only [Atlas.edge,if_pos real,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at g
  obtain ⟨⟨q,e⟩,_⟩ := g
  rw [action_append] at ret
  have tail := ih (i := r.target i b) ⟨q,image.trans e⟩ ret
  obtain ⟨size,_,matchEdge⟩ := fit ⟨i,key.1⟩
  obtain ⟨s,t,m⟩ := matchEdge b real (Nat.ne_of_gt tail.pos)
  have cost : p.bill (p.label i) b = total true xs [b] :=
    m.trans (Rate.permute _ key.2).symm
  rw [along,← cost]
  apply Path.step (Nat.pos_of_ne_zero s) size
  rwa [t]

end Pinwheel.Collective.Five
