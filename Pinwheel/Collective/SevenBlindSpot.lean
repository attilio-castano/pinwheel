import Pinwheel.Collective.SevenJoint

/-! A record can guide a later reader, but suppose the device
itself cannot use the particular data bit it just saved. At every
capture we hide just that sample from the local controller. It can
still use the other input, the time and all remaining samples. -/
namespace Pinwheel.Collective.Seven.Record

variable {W : Type}

namespace Net

def control (u v : W) (gate : Gate W) : Log W → List (Option Bool × Bool)
  | [] => []
  | s :: h =>
    ((if gate h s then none else some (s u)), s v) :: control u v gate h

/-- Only the captured lane in the capture tick is hidden.
This is much more restrictive than a general feedback network. -/
def Detached (p : Net W) (i : Voter) (b : Bool) (u v : W) (f : Gate W) :=
  ∀ g h, control u v f g = control u v f h →
    p.send i b g = p.send i b h ∧
    ∀ s r, s v = r v → f g s = f h r

structure Separate (p : Net W) (n : Nat) (u : Voter → Bool → W)
    (f : Voter → Bool → Gate W) : Prop extends p.Online n u f where
  controlOnly : ∀ i b, p.Detached i b (u i b) (u i (!b)) (f i b)

def Shadow (x : Votes) (w : W) (u : Voter → Bool → W) (f : Voter → Bool → Gate W)
    (g h : Log W) :=
  Omits w g h ∧ ∀ i,
    let b := x i
    control (u i b) (u i (!b)) (f i b) g = control (u i b) (u i (!b)) (f i b) h

variable {p : Net W} {n t : Nat} {x : Votes} {g h : Log W}
  {i j k : Voter} {b : Bool} {s r : State W} {w : W}
  {u v : Voter → Bool → W} {f : Voter → Bool → Gate W}

theorem Separate.outside (d : p.Separate n u f)
    (all : ∀ m, u m b = u i b → x m = b) (m) :
    u m (!(x m)) ≠ u i b := by
  intro eq
  by_cases a : x m = b
  · rw [a] at eq
    exact d.toWired.disjoint i m b eq.symm
  have opp : (!(x m)) = b := by cases e : x m <;> cases b <;> simp_all
  rw [opp] at eq
  exact a (all m eq)

theorem Separate.matching (d : p.Separate n u f) (z : Shadow x w u f g h)
    (edge : p.Step x j h s) : p.Step x j g s := by
  have eq (i) := (d.controlOnly i (x i) _ _ (z.2 i)).1
  intro v
  simpa only [Low,eq] using edge v

theorem Shadow.update (z : Shadow x (u i b) u f g h) (d : p.Separate n u f)
    (all : ∀ m, u m b = u i b → x m = b)
    (apart : ∀ v, v ≠ u i b → r v = s v)
    (heard : r (u i b) ≠ s (u i b) → ∀ m, u m b = u i b → f m b g s = true) :
    Shadow x (u i b) u f (r::g) (s::h) := by
  constructor
  · intro v hv
    simp [apart v hv,z.1 _ hv]
  intro m
  have other := apart _ (d.outside all m)
  have update := (d.controlOnly m (x m) g h (z.2 m)).2 r s other
  simp only [control,update,other,z.2,List.cons.injEq,Prod.mk.injEq,and_true]
  by_cases eq : r (u m (x m)) = s (u m (x m))
  · rw [eq]
  have hit : u m (x m) = u i b := Classical.byContradiction fun ne => eq (apart _ ne)
  have same : x m = b := by
    apply Classical.byContradiction
    intro ne
    have inv : x m = !b := by cases e : x m <;> cases b <;> simp_all
    rw [inv] at hit
    exact d.toWired.disjoint i m b hit.symm
  rw [hit] at eq
  have on : f m (x m) h s = true := by
    rw [← (d.controlOnly m (x m) g h (z.2 m)).2 s s rfl]
    rw [same] at hit ⊢
    exact heard eq m hit
  simp [on]

theorem Separate.advance (d : p.Separate n u f)
    (all : ∀ m, u m b = u i b → x m = b) (wr : p.writes j (u i b))
    (z : Shadow x (u i b) u f g h)
    (a : p.Allows x j g) (len : g.length + (t+1) = n)
    (old : p.Locked x j (t+1) g b)
    (edge : p.Step x j h s) :
    ∃ r, p.Step x j g r ∧ Shadow x (u i b) u f (r::g) (s::h) ∧
      p.Locked x j t (r::g) b := by
  classical
  have step := d.matching z edge
  by_cases take : ∀ m, u m b = u i b → f m b g s = true
  · let r : State W := fun v => if v = u i b then true else s v
    have alt : p.Step x j g r := by
      intro v
      by_cases hit : v = u i b
      · subst v
        simp [r,wr]
      simpa [r,hit] using step v
    exact ⟨r,alt,z.update d all (by intro v ne; simp [r,ne]) (fun _ => take),
      d.toOnline.stay a len old alt (all i rfl) wr (by simp [r])⟩
  obtain ⟨k,no⟩ := Classical.not_forall.mp take
  obtain ⟨same,miss⟩ := Classical.not_imp.mp no
  exact ⟨s,step,z.update d all (fun _ _ => rfl) (fun ne => (ne rfl).elim),
    d.toOnline.stay a len old step (all k same) (same.symm ▸ wr) (fun hit => (miss hit).elim)⟩

end Net

end Pinwheel.Collective.Seven.Record
