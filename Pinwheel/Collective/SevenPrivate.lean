import Pinwheel.Collective.SevenCapture

/-! A receive lane with no other source is allowed. The observer
may integrate wired feedback through it. One other input remains. -/
namespace Pinwheel.Collective.Seven.Record

variable {W : Type}

namespace Net

def Private (p : Net W) (i : Voter) (u : W) := ∀ k, p.writes k u → k = i

def view (u v : W) (h : Log W) := h.map (fun s => (s u, s v))

/-- The only locality requirement is for a receiver using a
private feedback wire. Otherwise even full past information is fine. -/
structure Local (p : Net W) (i : Voter) (b : Bool) (u v : W) : Prop where
  send : ∀ g h, view u v g = view u v h → p.send i b g = p.send i b h
  read : ∀ g h, view u v g = view u v h → p.read i b g = p.read i b h

variable {p : Net W} {i j k : Voter} {b : Bool} {u v : W}
  {x y : Votes} {n : Nat} {g h : Log W} {s r : State W}

theorem Private.resolve (pr : p.Private i u) (vote : x i = b)
    (honest : i ≠ j) (step : p.Step x j h s) :
    s u = true ↔ p.writes i u ∧ p.send i b h u = true := by
  obtain ⟨l,r⟩ := step u
  constructor
  · intro a
    rcases r a with f|⟨k,wr,drive⟩
    · exact (honest (pr _ f).symm).elim
    rw [pr k wr, vote] at drive
    exact ⟨pr k wr ▸ wr,drive⟩
  intro a
  exact l ⟨i,honest,a.1,by rw [vote]; exact a.2⟩

theorem Local.path (loc : p.Local i b u v) (pr : p.Private i u)
    (vx : x i = b) (vy : y i = b) (good : i ≠ j) (also : i ≠ k)
    (valid : p.Allows x j g) (legal : p.Allows y k h)
    (same : g.map (fun s => s v) = h.map (fun s => s v)) :
    view u v g = view u v h := by
  induction valid generalizing h
  · cases legal <;> simp_all [view]
  rename_i g s yes edge ih
  cases legal
  · simp at same
  rename_i h r possible step
  simp only [List.map_cons, List.cons.injEq] at same
  have rest := ih possible same.2
  have eq : s u = r u :=
    Bool.eq_iff_iff.mpr (by rw [pr.resolve vx good edge, pr.resolve vy also step,loc.send g h rest])
  simp only [view,List.map_cons, eq,same.1]
  exact congrArg (List.cons _) rest

theorem Local.other (loc : p.Local i b u v) (pr : p.Private i u) :
    p.Usable n i b v := by
  apply whole
  rintro g h ⟨_,j,x,good,vx,a⟩ ⟨_,k,y,also,vy,c⟩ eq
  exact loc.read _ _ (loc.path pr vx vy good also a c eq)

theorem Local.closed (loc : p.Local i b u v) (pr : p.Private i u) (pv : p.Private i v)
    (vx : x i = b) (vy : y i = b) (good : i ≠ j) (also : i ≠ k)
    (valid : p.Allows x j g) (legal : p.Allows y k h)
    (same : g.length = h.length) : view u v g = view u v h := by
  induction valid generalizing h
  · cases legal <;> simp_all [view]
  rename_i g s yes edge ih
  cases legal
  · simp at same
  rename_i h r possible step
  simp only [List.length_cons, Nat.succ.injEq] at same
  have rest := ih possible same
  have eq (w) (own : p.Private i w) : s w = r w :=
    Bool.eq_iff_iff.mpr (by rw [own.resolve vx good edge, own.resolve vy also step,loc.send g h rest])
  simp only [view,List.map_cons,eq u pr,eq v pv]
  exact congrArg (List.cons _) rest

theorem Local.outside (loc : p.Local i b u v) (pr : p.Private i u)
    (ok : p.Works n) : ¬ p.Private i v := by
  intro pv
  obtain ⟨j,good⟩ := (show ∀ i : Voter, ∃ j, i ≠ j by decide +kernel) i
  have honest (x : Votes) (k : Voter) : p.Allows x k (p.run x (fun _ => False) n) :=
    p.run_ok _ _ (fun _ h => h.elim)
  have lose := ok.outvoted (b:=b) (honest _ _) (honest _ j) good (run_length ..)
  have win : p.read i b (p.run (uniform b) (fun _ => False) n) = b :=
    ok.valid _ _ _ (honest (uniform b) j) (run_length ..) b (fun _ _ => rfl) i good
  have match' := loc.closed pr pv (x:=odd i b) (y:=uniform b)
    (by simp [odd]) rfl good good (honest _ j) (honest _ j) (by simp [run_length])
  have eq := (loc.read _ _ match').symm
  rw [lose,win] at eq
  cases b <;> contradiction

/-- If we sample a private pin, spend the proof's entire information
budget on the other pin instead. This choice is independent of the bit. -/
noncomputable def exposed (p : Net W) (i : Voter) (u v : W) : W := by
  classical
  exact if p.Private i u then v else u

structure Record (p : Net W) (n : Nat) (i : Voter) (b : Bool) (u v : W) : Prop where
  saved : p.Usable n i b u
  locality : p.Private i u → p.Local i b u v

/-- The extra physical cost of requiring a normal record. -/
structure Necessary (p : Net W) (n : Nat) (i : Voter) (b : Bool) (w : W) : Prop where
  blind : p.Blind n i b w
  outside : ¬p.writes i w
  two : ∃ j k, p.writes j w ∧ p.writes k w ∧ j ≠ k

theorem Record.visible (a : p.Record n i b u v) (ok : p.Works n) :
    p.Usable n i b (p.exposed i u v) ∧ ¬p.Private i (p.exposed i u v) := by
  unfold exposed
  split
  · rename_i own
    exact ⟨(a.locality own).other own, (a.locality own).outside own ok⟩
  exact ⟨a.saved,by assumption⟩

theorem Record.cost (a : p.Record n i b u v) (ok : p.Works n) :
    p.Necessary n i b (p.exposed i u v) := by
  obtain ⟨use, remote⟩ := a.visible ok
  obtain ⟨j,bad⟩ := Classical.not_forall.mp remote
  obtain ⟨writes,ne⟩ := Classical.not_imp.mp bad
  obtain ⟨k, _, neq, other⟩ := use.second ok (Ne.symm ne) writes
  exact ⟨use.blind, use.blind.noSelf ok writes (Ne.symm ne), j, k, writes, other, Ne.symm neq⟩

end Net

end Pinwheel.Collective.Seven.Record
