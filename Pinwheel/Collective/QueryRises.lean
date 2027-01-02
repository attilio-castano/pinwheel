import Pinwheel.Collective.QueryTerm

/-! Every elementary test must be readable at one electrical threshold.
Two marked tests cannot even share a multi-level wire. -/
namespace Pinwheel.Collective.Query

open Classical Pooling Crossing

variable {A I : Type} {n k m : Nat} {f : Rows n → A}
variable {p s : Rows n} {i j : Fin n} {b c : Fin k} {a : Fin m}
variable {x y z : Chart f k m}
variable {u v : Term f k m}
variable {e : Chart f k m → I → Nat} {r t : Nat} {l : I}

def Rise (e : Chart f k m → I → Nat) (u : Term f k m) (l : I) :=
  e (prior u) l < e u.form l

theorem necessary (emb : Embeds e below) (u : Term f k m) : ∃ l, Rise e u l := by
  obtain ⟨l,bad⟩ := not_forall.mp (fun h => prior.strict u ((emb _ _).mpr h))
  exact ⟨l,Nat.lt_of_not_le bad⟩

theorem Rise.test (sh : Shared e) (emb : Embeds e below) (pass : Rise e u l) :
    below u.form x ↔ e u.form l ≤ e x l := by
  refine ⟨fun h => (emb _ _).mp h l,?_⟩
  intro high
  apply byContradiction
  intro no
  have ne : u.form ≠ meet u.form x := fun eq => no (eq.symm ▸ meet.right u.form x)
  have low := (emb _ _).mp (Term.cover (meet.left _ _) ne) l
  rw [sh,Nat.min_eq_left high] at low
  exact Nat.not_lt_of_le low pass

theorem Rise.unique (sh : Shared e) (emb : Embeds e below) (cap : Levels e 2)
    (a : Rise e u l) (b : Rise e v l) : u = v := by
  have small := cap u.form l
  have tiny := cap v.form l
  apply Term.eq
  apply below.anti
  · apply (a.test sh emb).mpr; unfold Rise at b; omega
  apply (b.test sh emb).mpr
  unfold Rise at a
  omega

theorem Marked.full (on : Marked u) (sub : below u.form v.form) : u = v := by
  obtain ⟨i,b,a,h⟩ := on
  exact Term.eq (Term.kept sub h).symm

theorem Rise.alone (sh : Shared e) (emb : Embeds e below) (u v : Spike f k m)
    (a : Rise e u.val l) (b : Rise e v.val l) : u = v := by
  apply Subtype.ext
  rcases Nat.le_total (e u.val.form l) (e v.val.form l) with low|low
  · exact u.property.full ((a.test sh emb).mpr low)
  exact (v.property.full ((b.test sh emb).mpr low)).symm

theorem Budget.bits (use : Budget f k m 2 r true) (num : Whole (Term f k m) t) : t ≤ r := by
  obtain ⟨J,c,cap,lim,ok,shared⟩ := use
  have sh := shared rfl
  have emb := sh.embed ok
  exact count num cap _ (necessary emb) (fun _ _ _ => Rise.unique sh emb lim)

theorem Budget.pulses (use : Budget f k m t r true) {s : Nat}
    (num : Whole (Spike f k m) s) : s ≤ r := by
  obtain ⟨J,c,cap,_,ok,shared⟩ := use
  have sh := shared rfl
  have emb := sh.embed ok
  exact count num cap (fun x => Rise c x.val) (fun x => necessary emb x.val)
    (fun x y _ => Rise.alone sh emb x y)

end Pinwheel.Collective.Query
