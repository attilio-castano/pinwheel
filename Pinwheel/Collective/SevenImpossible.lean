import Pinwheel.Collective.SevenTrio

/-! No all-success fixed-width record solution with two
inputs and isolated capture. No bound on the number of buses or
outputs. This is an impossibility in the model, not a statement
about all possible meanings of a decision on Pinwheel. -/
namespace Pinwheel.Collective.Seven.Record

variable {W : Type}

namespace Net

variable {p : Net W} {n t : Nat} {x : Votes} {g h : Log W}
  {i j k : Voter} {b : Bool} {s r : State W} {w : W}
  {u v : Voter → Bool → W} {f : Voter → Bool → Gate W}

theorem Separate.false (d : p.Separate n u f) : False := by
  classical
  obtain ⟨b,i,j,k,q,a,c,ne,iq,kq⟩ := d.toWired.wedge
  obtain ⟨r,_,wr,_⟩ := (d.cost q (!b)).two
  let x : Votes := fun m => if u m (!b) = u q (!b) then !b else b
  let h := p.run x (fun _ => False) n
  have valid (j) : p.Allows x j h := p.run_ok x n (fun _ e => e.elim)
  have len : h.length = n := p.run_length ..
  have first := d.toOnline.pairAll (t:=0) (x:=x) (by simp [x,iq]) (by simp [x,kq])
    a c ne (valid j) len
  have second := d.cohort (fun m eq => by simp [x,eq]) wr (valid r) len
  obtain ⟨m,good,also⟩ := (show ∀ i j : Voter, ∃ k, k ≠ i ∧ k ≠ j by decide +kernel) j r
  have bad : b = !b := (first m good).symm.trans (second m also)
  cases b <;> contradiction

/-- A receive stream that always returns the declared number
of bits by the deadline. Each voter can load a different program
for each proposal. If a guard tests the data bit at every capture,
allow unrestricted feedback but the recorded level is fixed. -/
structure Normal (p : Net W) (n : Nat) (u v : Voter → Bool → W)
    (f : Voter → Bool → Gate W) : Prop where
  pins : ∀ i, (u i false = u i true ∧ v i false = v i true) ∨
    (u i false = v i true ∧ v i false = u i true)
  saved : ∀ i b, p.Saved n i b (u i b) (f i b)
  localView : ∀ i b, p.Local i b (u i b) (v i b)
  capture : ∀ i b, p.Detached i b (u i b) (v i b) (f i b) ∨
    ∃ c, ∀ h s, f i b h s = true → s (u i b) = c

theorem Normal.layout (d : p.Normal n u v f) : p.Layout n u v := by
  refine ⟨d.pins,?_⟩
  intro i b
  exact ⟨⟨f i b,d.saved i b⟩,fun _ => d.localView i b⟩

theorem Normal.independent (d : p.Normal n u v f) (ok : p.Works n) (i b) :
    p.Detached i b (u i b) (v i b) (f i b) := by
  rcases d.capture i b with goal|⟨c,hit⟩
  · exact goal
  obtain ⟨j,_,a,_⟩ := (d.layout.cost ok i b).two
  have good := ((d.layout.cost ok i b).force a).1
  have legal (x j) : p.Allows x j (p.run x (fun _ => False) n) :=
    p.run_ok x n (fun _ h => h.elim)
  have lose := ok.outvoted (legal (odd i b) i) (legal _ j) good (run_length ..)
  have win : p.read i b (p.run (uniform b) (fun _ => False) n) = b :=
    ok.valid _ _ _ (legal (uniform b) j) (run_length ..) b (fun _ _ => rfl) i good
  obtain ⟨_,size,read⟩ := d.saved i b
  have l : p.live n i b (p.run (odd i b) (fun _ => False) n) :=
    ⟨run_length ..,j,_,good,by simp [odd],legal _ _⟩
  have r : p.live n i b (p.run (uniform b) (fun _ => False) n) :=
    ⟨run_length ..,j,_,good,rfl,legal _ _⟩
  have fixed (h) := bits_const (f i b) (u i b) c h (fun s _ g => hit g s)
  have same := read _ _ l r (by rw [fixed,size _ l,fixed,size _ r])
  rw [lose,win] at same
  cases b <;> contradiction

theorem Normal.impossible (d : p.Normal n u v f) : ¬p.Works n := by
  intro ok
  have eq (i b) : v i b = u i (!b) := by
    obtain ⟨a,c⟩ := d.layout.switch ok i
    cases b
    · exact c
    exact a.symm
  have controlOnly (i b) : p.Detached i b (u i b) (u i (!b)) (f i b) :=
    eq i b ▸ d.independent ok i b
  apply Separate.false (p:=p) (n:=n) (u:=u) (f:=f)
  refine ⟨⟨d.layout.wired ok d.localView, d.saved,?_⟩,controlOnly⟩
  intro i b h s r _ same
  exact (controlOnly i b h h rfl).2 s r same

end Net

end Pinwheel.Collective.Seven.Record
