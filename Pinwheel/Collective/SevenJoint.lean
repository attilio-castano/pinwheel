import Pinwheel.Collective.SevenPrefix

/-! Two voters for b on different recording wires, with one
possible writer in common. Either wire can be disturbed at each
instant without disturbing what the other voter now records. -/
namespace Pinwheel.Collective.Seven.Record

variable {W : Type}

namespace Net

/-- The capture predicate at this tick can use both local inputs
and any past history. In particular it can use earlier RX bits. -/
structure Online (p : Net W) (n : Nat) (u : Voter → Bool → W)
    (f : Voter → Bool → Gate W) : Prop extends p.Wired n u where
  save : ∀ i b, p.Saved n i b (u i b) (f i b)
  now : ∀ i b h s r, s (u i b) = r (u i b) → s (u i (!b)) = r (u i (!b)) →
    f i b h s = f i b h r

def Locked (p : Net W) (x : Votes) (j : Voter) (t : Nat) (h : Log W) (b : Bool) :=
  ∀ i, i ≠ j → p.read i (x i) (p.finish x j t h) = b

variable {p : Net W} {n t : Nat} {x : Votes} {g h : Log W}
  {i j k : Voter} {b : Bool} {s r : State W} {w : W}
  {u v : Voter → Bool → W} {f : Voter → Bool → Gate W}

theorem Works.transfer (ok : p.Works n) (yes : p.Allows x j h)
    (len : h.length + t = n) (good : i ≠ j)
    (bit : p.read i (x i) (p.finish x j t h) = b) : p.Locked x j t h b := by
  intro k also
  exact (ok.agree _ _ _ (yes.finish t) ((p.finish_length ..).trans len) k i also good).trans bit

theorem Wired.start (d : p.Wired n u) (vote : x i = b) (wr : p.writes j (u i b)) :
    p.Locked x j n [] b := by
  have force := (d.cost i b).force wr
  apply d.works.transfer (.start) (by simp) force.1
  apply (d.cost i b).blind.forces d.works (Allows.finish .start n)
    (by simp [finish_length]) force.1 vote wr
  exact p.finish_held _ _ _ wr (by simp [Held])

theorem Online.stay (d : p.Online n u f) (a : p.Allows x j h)
    (len : h.length + (t+1) = n) (old : p.Locked x j (t+1) h b)
    (edge : p.Step x j h s) (vote : x i = b) (wr : p.writes j (u i b))
    (mute : f i b h s = true → s (u i b) = true) : p.Locked x j t (s::h) b := by
  have good := ((d.cost i b).force wr).1
  apply d.works.transfer (a.next edge) (by simp; omega) good
  rw [vote,(d.save i b).quiet a len good vote wr edge mute,← vote]
  exact (old _ good).trans vote.symm

theorem Online.pair (d : p.Online n u f) (vote : x i = b) (also : x k = b)
    (wr : p.writes j (u i b)) (other : p.writes j (u k b)) (ne : u i b ≠ u k b)
    (a : p.Allows x j h) (len : h.length + (t+1) = n) (old : p.Locked x j (t+1) h b)
    (edge : p.Step x j h s) : p.Locked x j t (s::h) b := by
  classical
  let r : State W := fun w => if w = u i b then true else s w
  have alt : p.Step x j h r := by
    intro w
    by_cases hit : w = u i b
    · subst w
      simp [r,wr]
    simpa [r,hit] using edge w
  have same := d.stay a len old alt vote wr (by simp [r])
  have good := ((d.cost k b).force other).1
  have v : s (u k b) = r (u k b) := by simp [r,Ne.symm ne]
  have v' : s (u k (!b)) = r (u k (!b)) :=
    by simp [r,Ne.symm (d.toWired.disjoint i k b)]
  apply d.works.transfer (a.next edge) (by simp; omega) good
  rw [also,(d.save k b).same a len good also other edge alt (d.now _ _ h s r v v') v]
  simpa only [also] using same k good

theorem Online.pairAll (d : p.Online n u f) (vote : x i = b) (also : x k = b)
    (wr : p.writes j (u i b)) (other : p.writes j (u k b)) (ne : u i b ≠ u k b)
    (a : p.Allows x j h) (len : h.length + t = n) : p.Locked x j t h b := by
  induction a generalizing t
  · simp at len
    subst t
    exact d.toWired.start vote wr
  rename_i g s a step ih
  rw [List.length_cons] at len
  have before : g.length + (t+1) = n := by omega
  exact d.pair vote also wr other ne a before (ih before) step

end Net

end Pinwheel.Collective.Seven.Record
