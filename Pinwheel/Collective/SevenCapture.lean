import Pinwheel.Collective.SevenTranscript

/-! Can a sole writer mimic an arbitrary fixed-length record?
Observe a single wire. Grant the recorder arbitrary access to all
other signals at the sampling instant, and to the full past. -/
namespace Pinwheel.Collective.Seven.Record

variable {W : Type}

namespace Net

abbrev Gate (W : Type) := Log W → State W → Bool

/-- Latest bit first. We let the reader do any local decoding. -/
def bits (gate : Gate W) (w : W) : Log W → List Bool
  | [] => []
  | s :: h => if gate h s then s w :: bits gate w h else bits gate w h

def live (p : Net W) (n : Nat) (i : Voter) (b : Bool) (h : Log W) : Prop :=
  h.length = n ∧ ∃ j x, i ≠ j ∧ x i = b ∧ p.Allows x j h

/-- Sampling can depend even on the bit being recorded.
The deadline and capture count must hold for every legal history. -/
def Usable (p : Net W) (n : Nat) (i : Voter) (b : Bool) (w : W) : Prop :=
  ∃ (gate : Gate W) (width : Nat),
    (∀ h, p.live n i b h → (bits gate w h).length = width) ∧
    ∀ g h, p.live n i b g → p.live n i b h →
      bits gate w g = bits gate w h → p.read i b g = p.read i b h

variable {gate : Gate W} {w : W} {b : Bool} {h : Log W}
  {p : Net W} {n : Nat} {i j : Voter} {x : Votes}

theorem bits_const (gate : Gate W) (w : W) (c : Bool) (h : Log W)
    (same : ∀ s ∈ h, ∀ g, gate g s = true → s w = c) :
    bits gate w h = List.replicate (bits gate w h).length c := by
  induction h
  · rfl
  rename_i s h ih
  have t := ih fun r hr => same r (by simp [hr])
  rw [bits]
  split
  · rename_i hit
    rw [List.length_cons,List.replicate_succ,same s (by simp) h hit]
    exact congrArg (List.cons c) t
  exact t

theorem Usable.blind (use : p.Usable n i b w) : p.Blind n i b w := by
  obtain ⟨f, m, size, sole⟩ := use
  intro x y j k g h a c ag ah uj uk bx by' l r
  have left : p.live n i b g := ⟨ag,j,x,uj,bx,a⟩
  have right : p.live n i b h := ⟨ah,k,y,uk,by',c⟩
  apply sole _ _ left right
  rw [bits_const f w true g (fun s mem _ _ => l s mem),
    bits_const f w true h (fun s mem _ _ => r s mem),size _ left,size _ right]

def initial (f : Nat → Bool) : Nat → List Bool
  | 0 => []
  | t+1 => f t :: initial f t

theorem code (l : List Bool) : ∃ f, initial f l.length = l := by
  induction l
  · exact ⟨fun _ => false,rfl⟩
  rename_i b l ih
  obtain ⟨f, rfl'⟩ := ih
  have eq : ∀ k ≤ l.length, initial (fun t => if t = l.length then b else f t) k = initial f k := by
    intro k
    induction k
    · exact fun _ => rfl
    rename_i k ih
    intro le
    simp [initial, (show k ≠ l.length by omega),ih (by omega)]
  refine ⟨fun t => if t = l.length then b else f t, ?_⟩
  simp [initial,eq,rfl']

theorem supply (x) (gate : Gate W) (f : Nat → Bool) (n)
    (only : ∀ u, p.writes u w ↔ u = j) :
    ∃ h, p.Allows x j h ∧ h.length = n ∧ bits gate w h = initial f (bits gate w h).length := by
  classical
  induction n
  · exact ⟨[],.start,rfl,rfl⟩
  rename_i t ih
  obtain ⟨h,valid,len,word⟩ := ih
  let r : State W := fun v =>
    if v = w then f (bits gate w h).length else p.row x h (fun _ => False) v
  have step : p.Step x j h r := by
    intro u
    by_cases he : u = w
    · subst u
      simp [Low, only] <;> grind
    simp only [r,if_neg he,row,decide_eq_true_eq]
    grind
  refine ⟨r :: h, .next valid step, by simp [len], ?_⟩
  rw [bits]
  split
  · rw [List.length_cons,initial]
    simp only [r, if_true]
    exact congrArg (List.cons _) word
  exact word

theorem Usable.second (use : p.Usable n i b w) (ok : p.Works n)
    (other : i ≠ j) (writes : p.writes j w) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ p.writes k w := by
  apply Classical.byContradiction
  intro unique
  have diff := use.blind.noSelf ok writes other
  have only : ∀ k, p.writes k w ↔ k = j := by
    grind
  obtain ⟨f, m, size, read⟩ := use
  let g := p.run (odd i b) (fun _ => False) n
  have a (j : Voter) : p.Allows (odd i b) j g :=
    p.run_ok _ _ (fun _ h => h.elim)
  have hard := ok.outvoted (a i) (a j) other (run_length ..)
  have valid : p.live n i b g := ⟨run_length ..,j,_,other,by exact if_pos rfl,a j⟩
  obtain ⟨target, eq⟩ := code (bits f w g)
  obtain ⟨h, yes, len, data⟩ := supply (uniform b) f target n only
  have v : p.live n i b h := ⟨len,j,uniform b,other,rfl,yes⟩
  have equal := (size g valid).trans (size h v).symm
  have same := read _ _ valid v (eq.symm.trans (by rw [equal]; exact data.symm))
  have need : p.read i b h = b :=
    ok.valid _ _ _ yes len b (fun _ _ => rfl) i other
  cases b <;> simp_all

/-- Observing even the whole second input is a special case.
This handles an RX pin wired only to oneself. -/
theorem whole (observe : ∀ g h, p.live n i b g → p.live n i b h →
    g.map (fun r => r w) = h.map (fun r => r w) → p.read i b g = p.read i b h) :
    p.Usable n i b w := by
  let take : Gate W := fun _ _ => true
  have all (h : Log W) : bits take w h = h.map (fun r => r w) := by
    induction h <;> simp_all [take,bits]
  refine ⟨take,n,?_,?_⟩
  · intro h v
    simp [all,v.1]
  simpa only [all] using observe

end Net

end Pinwheel.Collective.Seven.Record
