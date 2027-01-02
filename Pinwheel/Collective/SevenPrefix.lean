import Pinwheel.Collective.SevenWitness

/-! What decision can one driver still force by holding all
its wires low from now on? The controller may choose capture times
adaptively. Only the record size at deadline has to be fixed. -/
namespace Pinwheel.Collective.Seven.Record

variable {W : Type}

namespace Net

def Saved (p : Net W) (n : Nat) (i : Voter) (b : Bool) (w : W)
    (f : Gate W) : Prop :=
  ∃ width, (∀ h, p.live n i b h → (bits f w h).length = width) ∧
    ∀ g h, p.live n i b g → p.live n i b h →
      bits f w g = bits f w h → p.read i b g = p.read i b h

noncomputable def finish (p : Net W) (x : Votes) (j : Voter) : Nat → Log W → Log W
  | 0, h => h
  | n+1, h => finish p x j n (p.row x h (p.writes j) :: h)

variable {p : Net W} {n t : Nat} {x : Votes} {g h : Log W}
  {i j k : Voter} {b : Bool} {s r : State W} {w : W}
  {u v : Voter → Bool → W} {f : Voter → Bool → Gate W}

theorem jam (p : Net W) (x j h) :
    p.Step x j h (p.row x h (p.writes j)) := by
  intro u
  simp only [row,decide_eq_true_eq]
  grind

theorem Allows.finish (valid : p.Allows x j h) (t) :
    p.Allows x j (p.finish x j t h) := by
  induction t generalizing h
  · exact valid
  rename_i t ih
  apply ih
  exact .next valid (p.jam x j h)

theorem finish_length (p : Net W) (x j t h) :
    (p.finish x j t h).length = h.length + t := by
  induction t generalizing h
  · rfl
  rename_i t ih
  rw [finish,ih,List.length_cons]
  omega

theorem finish_held (p : Net W) (x h t) (wr : p.writes j w) (covered : Held w h) :
    Held w (p.finish x j t h) := by
  induction t generalizing h
  · exact covered
  rename_i t ih
  apply ih
  simp_all [Held,row]

/-- Reverse chronological order. The unseen prefix of this list
consists entirely of lows. -/
def Pads (before after : List Bool) :=
  ∃ m, after = List.replicate m true ++ before

variable {z y a : List Bool} {gate : Gate W}

theorem Pads.keep (z) : Pads z z := by
  exact ⟨0,rfl⟩

theorem Pads.skip (h : Pads (true :: z) y) : Pads z y := by
  obtain ⟨m,rfl⟩ := h
  exact ⟨m+1,by simp [List.replicate_succ']⟩

theorem Pads.eq (u : Pads a z) (v : Pads a y) (same : z.length = y.length) : z = y := by
  obtain ⟨m,rfl⟩ := u
  obtain ⟨k,rfl⟩ := v
  simp at same
  rw [same]

theorem finish_bits (p : Net W) (x h t) (wr : p.writes j w) (gate : Gate W) :
    Pads (bits gate w h) (bits gate w (p.finish x j t h)) := by
  induction t generalizing h
  · exact Pads.keep _
  rename_i t ih
  rw [finish]
  have rest := ih (p.row x h (p.writes j) :: h)
  rw [bits] at rest
  split at rest
  · have sunk : p.row x h (p.writes j) w = true := by simp [row,wr]
    rw [sunk] at rest
    exact rest.skip
  exact rest

theorem Saved.mute (store : p.Saved n i b w gate)
    (l : p.live n i b g) (q : p.live n i b h)
    (a : Pads z (bits gate w g)) (c : Pads z (bits gate w h)) :
    p.read i b g = p.read i b h := by
  obtain ⟨_,len,read⟩ := store
  exact read _ _ l q (a.eq c ((len _ l).trans (len _ q).symm))

theorem finish_live (a : p.Allows x j h) (len : h.length + t = n)
    (good : i ≠ j) (vote : x i = b) :
    p.live n i b (p.finish x j t h) := by
  exact ⟨by rw [finish_length,len],j,x,good,vote,a.finish t⟩

theorem Saved.quiet (store : p.Saved n i b w gate)
    (yes : p.Allows x j h) (len : h.length + (t+1) = n)
    (good : i ≠ j) (vote : x i = b) (wr : p.writes j w) (next : p.Step x j h s)
    (silent : gate h s = true → s w = true) :
    p.read i b (p.finish x j t (s::h)) = p.read i b (p.finish x j (t+1) h) := by
  apply store.mute (finish_live (.next yes next) (by simp; omega) good vote)
    (finish_live yes len good vote) (z:=bits gate w h) _ (p.finish_bits _ _ _ wr gate)
  have left := p.finish_bits x (s::h) t wr gate
  rw [bits] at left
  split at left
  · rw [silent (by assumption)] at left
    exact left.skip
  exact left

theorem Saved.same (store : p.Saved n i b w gate)
    (yes : p.Allows x j h) (len : h.length + (t+1) = n)
    (good : i ≠ j) (vote : x i = b) (wr : p.writes j w)
    (first : p.Step x j h s) (next : p.Step x j h r)
    (copy : gate h s = gate h r) (value : s w = r w) :
    p.read i b (p.finish x j t (s::h)) = p.read i b (p.finish x j t (r::h)) := by
  apply store.mute (finish_live (.next yes first) (by simp; omega) good vote)
    (finish_live (.next yes next) (by simp; omega) good vote)
    (p.finish_bits _ _ _ wr gate)
  rw [bits,copy,value, ← bits]
  exact p.finish_bits _ _ _ wr gate

end Net

end Pinwheel.Collective.Seven.Record
