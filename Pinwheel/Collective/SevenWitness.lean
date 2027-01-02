import Pinwheel.Collective.SevenSwitch

/-! Any external wire used in a normally returning protocol
needs a second observer. Otherwise it is possible to change just
one voter's view and let this voter impersonate that execution. -/
namespace Pinwheel.Collective.Seven.Record

variable {W : Type}

namespace Net

variable (p : Net W)

def Omits (w : W) (g h : Log W) : Prop :=
  ∀ v, v ≠ w → g.map (fun s => s v) = h.map (fun s => s v)

/-- Compare two histories, both with i the sole dissenter. In
the first j forces w low. In the second i is faulty and simply
repeats what it did in the first. -/
noncomputable def copy (x : Votes) (w : W) : Nat → Log W
  | 0 => []
  | t+1 => p.row x (p.run x (fun v => v = w) t) (fun _ => False) :: copy x w t

variable {p} {x : Votes} {g h : Log W} {n : Nat}
  {i j k : Voter} {b : Bool} {w : W} {u v : Voter → Bool → W}

theorem copy_length (p : Net W) (x w n) : (p.copy x w n).length = n := by
  induction n <;> simp_all [copy]

theorem copy_same (p : Net W) (x w n) :
    Omits w (p.run x (fun v => v = w) n) (p.copy x w n) := by
  induction n
  · exact fun _ _ => rfl
  rename_i n ih
  intro v ne
  simp [run,copy,row,ne,ih v ne]

theorem Omits.pair (eq : Omits w g h) {a d} (a' : a ≠ w) (d' : d ≠ w) :
    view a d g = view a d h := by
  have l := eq a a'
  have r := eq d d'
  have join (q : Log W) :
      view a d q = (q.map fun s => s a).zip (q.map fun s => s d) := by
    induction q <;> simp_all [view]
  rw [join,join,l,r]

theorem copy_ok (p : Net W) (x : Votes) (n)
    (same : ∀ k, k ≠ i → ∀ g h, Omits w g h → p.send k (x k) g = p.send k (x k) h) :
    p.Allows x i (p.copy x w n) := by
  induction n
  · exact .start
  rename_i n ih
  apply Allows.next ih
  intro z
  have pair (k) (ne : k ≠ i) :
      p.Low x (p.run x (fun v => v = w) n) k z ↔ p.Low x (p.copy x w n) k z := by
    rw [Low,Low,same k ne _ _ (p.copy_same x w n)]
  simp only [row,decide_eq_true_eq,false_or]
  constructor
  · rintro ⟨k,ne,active⟩
    exact ⟨k,(pair k ne).mpr active⟩
  rintro ⟨k,active⟩
  by_cases ne : k = i
  · exact Or.inl (ne ▸ active.1)
  exact Or.inr ⟨k,(pair k ne).mp active⟩

structure Wired (p : Net W) (n : Nat) (u : Voter → Bool → W) : Prop where
  works : p.Works n
  cost : ∀ i b, p.Necessary n i b (u i b)
  separate : ∀ i k, u i false ≠ u k true
  localView : ∀ i b, p.Local i b (u i b) (u i (!b))

theorem Layout.wired (plan : p.Layout n u v) (ok : p.Works n)
    (locality : ∀ i b, p.Local i b (u i b) (v i b)) : p.Wired n u := by
  refine ⟨ok,plan.cost ok,plan.separate ok,?_⟩
  intro i b
  obtain ⟨a,c⟩ := plan.switch ok i
  cases b
  · rw [Bool.not_false,← c]; exact locality i false
  rw [Bool.not_true,a]; exact locality i true

theorem Wired.disjoint (d : p.Wired n u) (i k b) : u i b ≠ u k (!b) := by
  cases b
  · exact d.separate i k
  exact Ne.symm (d.separate k i)

theorem Wired.witness (d : p.Wired n u) (i b) : ∃ k, k ≠ i ∧ u k b = u i b := by
  apply Classical.byContradiction
  intro alone
  have far (k) (h : k ≠ i) (c : Bool) : u k c ≠ u i b := by
    by_cases same : b = c
    · subst c
      exact fun eq => alone ⟨k,h,eq⟩
    have neq : b = !c := by cases b <;> cases c <;> simp_all
    rw [neq]
    exact d.disjoint k i c
  have copy' := p.copy_ok (odd i b) n (i:=i) (w:=u i b)
    (fun k ne g h a => (d.localView k _).send _ _ (a.pair (far k ne _) (far k ne _)))
  obtain ⟨j,_,able,_⟩ := (d.cost i b).two
  have good : i ≠ j := fun eq => (d.cost i b).outside (eq.symm ▸ able)
  have act := p.run_ok (odd i b) n (j:=j) (extra:=fun w => w = u i b)
    (fun _ eq => eq.symm ▸ able)
  have vote := (d.cost i b).blind.forces d.works act (run_length ..)
    good (by simp [odd]) able (p.run_low _ _ (extra:=fun w => w=u i b) rfl)
  obtain ⟨k,hi,hj⟩ := (show ∀ i j : Voter, ∃ k, k ≠ i ∧ k ≠ j by decide +kernel) i j
  have fresh := d.works.agree _ _ _ act (run_length ..) i k good hj
  have across := (d.localView k (odd i b k)).read _ _
    ((p.copy_same (odd i b) (u i b) n).pair (far k hi _) (far k hi _))
  have old := d.works.valid _ _ _ copy' (copy_length ..) (!b) (fun m ne => by simp [odd,ne]) k hi
  have wrong := vote.symm.trans (fresh.trans (across.trans old))
  cases b <;> contradiction

theorem Wired.only (d : p.Wired n u) (wr : p.writes j (u i b)) :
    ¬p.writes j (u k (!b)) := by
  intro other
  have collide (i m : Voter) (h : p.writes j (u i b)) (g : p.writes j (u m (!b))) :
      i = m := by
    have a := (d.cost i b).force h
    have c := (d.cost m (!b)).force g
    cases b
    · exact a.exclusive c d.works
    exact (c.exclusive a d.works).symm
  obtain ⟨z,ne,same⟩ := d.witness i b
  exact ne ((collide z k (same.symm ▸ wr) other).trans (collide i k wr other).symm)

def Supplier (p : Net W) (u : Voter → Bool → W) (b : Bool) (j : Voter) :=
  ∃ i, p.writes j (u i b)

theorem Wired.groups (d : p.Wired n u) :
    (members (p.Supplier u false)).length + (members (p.Supplier u true)).length ≤ 7 := by
  rw [← List.length_append]
  apply limit
  rw [List.nodup_append]
  refine ⟨members_nodup _,members_nodup _,?_⟩
  simp only [contains,Supplier]
  rintro k ⟨i,wr⟩ _ ⟨m,other⟩ rfl
  exact d.only (k:=m) wr other

theorem Wired.three (d : p.Wired n u) (b : Bool) :
    3 ≤ (members (p.Supplier u b)).length := by
  obtain ⟨i,_,h,_⟩ := (d.cost 0 b).two
  obtain ⟨j,k,v,w,ne⟩ := (d.cost i b).two
  have ij : i ≠ j := fun e => (d.cost i b).outside (e.symm ▸ v)
  have ik : i ≠ k := fun e => (d.cost i b).outside (e.symm ▸ w)
  apply subset_size (P:=p.Supplier u b) (l:=[i,j,k]) (by simp [ij,ik,ne])
  simp only [List.mem_cons,List.not_mem_nil,or_false,Supplier]
  rintro _ (rfl|rfl|rfl)
  · exact ⟨0,h⟩
  · exact ⟨i,v⟩
  exact ⟨i,w⟩

theorem Wired.trio (d : p.Wired n u) :
    ∃ b, (members (p.Supplier u b)).length = 3 := by
  have := d.groups
  have m := d.three false
  have a := d.three true
  by_cases left : (members (p.Supplier u false)).length = 3
  · exact ⟨false,left⟩
  exact ⟨true,by omega⟩

end Net

end Pinwheel.Collective.Seven.Record
