import Pinwheel.Collective.SwitchPrice

/-! Counting necessary public changes for a control word of arbitrary length. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {g : Nat → Nat}

abbrev Script := List (Frame × Frame)
def left (p : Script) := p.map Prod.fst
def right (p : Script) := p.map Prod.snd
def edits (K : Nat) (p : Script) := (p.map fun z => price K z.1 z.2).sum
def execute (K : Nat) (w : List Frame) : Op := fun q => (run K q w).1

def support (xs : List Nat) (g : Nat → Nat) :=
  xs.filter fun i => g i != i

variable {p l₁ l₂ : Script}

theorem cost : Cover (valid K) (execute K (left p)) (execute K (right p)) (edits K p) := by
  induction p
  · exact equal _ id
  · rename_i pair rest ih
    exact (frame K pair.1 pair.2).seq ih (fun _ => valid_step)

theorem lower (distinct : xs.Nodup) (bound : ∀ i ∈ xs, i < K)
    (act : ∀ i ∈ xs, ∃ a b, Maps K (left p) i i a ∧ Maps K (right p) i (g i) b) :
    (support xs g).length ≤ edits K p := by
  obtain ⟨out,le,mem⟩ := cost (p:=p) (K:=K)
  have clean : ((support xs g).map some).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.Pairwise.filter _ distinct)
    exact fun {_ _} ne h => ne (Option.some.inj h)
  have sub : (support xs g).map some ⊆ out := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨ok,ne⟩ := List.mem_filter.mp hi
    obtain ⟨a,b,h₁,h₂⟩ := act i ok
    unfold Maps Leads at h₁ h₂
    specialize mem (some i) (bound i ok)
    simp [execute,h₁,h₂] at mem
    exact mem (Ne.symm (bne_iff_ne.mp ne))
  simpa using Nat.le_trans (clean.length_le_of_subset sub) le

end Pinwheel.Collective.Switch
