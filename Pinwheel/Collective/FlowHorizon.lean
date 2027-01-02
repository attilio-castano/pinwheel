import Pinwheel.Collective.FlowMove

/-! What can an arbitrary sequence of shared votes write to direct registers?
Use the physical five-phase machine, without the ordering restriction.
A receiver can remember the prefix strictly before the last A vote. -/
namespace Pinwheel.Collective.Flow.Horizon

open Duplex
variable {ι ρ : Type} {x y : Pair} {xs ys zs : List Pair} {s u : Phase} {c d : Pair}
  {g : List ι} {w : List (Action ι)} {p : States ι} {i : ι}
  {h : List ρ} {v : List (Action ρ)} {q : States ρ} {j : ρ}

def snapshot : List Pair → Option (List Pair)
  | [] => none
  | x::xs => match snapshot xs with
    | none => if x.left then some [] else none
    | some ys => some (x::ys)

def early (s : Phase) := hold s == .early

def controls (i : ι) (w : List (Action ι)) := w.map (fun a => (a.keep,a.drop i))

/-- Before the last A we may need the exact phase. Afterwards, just one bit. -/
def Related (xs : List Pair) (s u : Phase) :=
  early s = early u ∧ (snapshot xs ≠ none → s = u)

theorem decompose (e : snapshot (x::xs) = snapshot (y::ys)) :
    snapshot xs = snapshot ys ∧ x.left = y.left ∧ (snapshot xs ≠ none → x = y) := by
  rw [snapshot,snapshot] at e
  cases a : snapshot xs <;> cases b : snapshot ys <;> simp [a,b] at e ⊢ <;> grind

theorem extendsAt (xs ys : List Pair) :
    snapshot (xs ++ ys) =
      match snapshot ys with
      | none => snapshot xs
      | some t => some (xs ++ t) := by
  induction xs
  · cases k : snapshot ys <;> simp [k,snapshot]
  rename_i x xs ih
  rw [List.cons_append,snapshot,ih]
  cases snapshot ys <;> rfl

theorem before (a : snapshot xs = some zs) : zs.length < xs.length := by
  induction xs generalizing zs
  · simp [snapshot] at a
  rename_i x xs ih
  rw [snapshot] at a
  cases e : snapshot xs
  · simp [e] at a
    simp [a.2]
  rename_i z
  have w := ih e
  simp [e] at a
  subst zs
  simpa using w

theorem bit :
    early (update s x c d) =
      if x.left then early s || (s == .live && d.left) else early s && c.left := by
  cases s <;> grind [early,hold,update]

theorem Related.advance (a : Related (x::xs) s u) (e : snapshot (x::xs) = snapshot (y::ys)) :
    Related xs (update s x c d) (update u y c d) := by
  obtain ⟨_,l,r⟩ := decompose e
  have k : x.left = true ∨ snapshot xs ≠ none → s = u := by
    intro h
    apply a.2
    rw [snapshot]
    cases t : snapshot xs <;> simp <;> grind
  constructor
  · rw [bit,bit,←l,a.1]
    split <;> grind
  intro m
  rw [k (.inr m),r m]

theorem Related.finish (a : Related (play g p w).words (p i) (q j))
    (z : controls i w = controls j v)
    (e : snapshot (play g p w).words = snapshot (play h q v).words) :
    early ((play g p w).finish i) = early ((play h q v).finish j) := by
  induction w generalizing v p q
  · cases v
    · exact a.1
    simp [controls] at z
  rename_i x w ih
  cases v
  · simp [controls] at z
  rename_i y v
  simp only [controls,List.map_cons,List.cons.injEq,Prod.mk.injEq] at z
  simp only [play] at a e ⊢
  apply ih _ z.2 (decompose e).1
  rw [next,next,z.1.1,z.1.2]
  exact a.advance e

theorem receiver (a : p i = q j) (z : controls i w = controls j v)
    (e : snapshot (play g p w).words = snapshot (play h q v).words) :
    early ((play g p w).finish i) = early ((play h q v).finish j) := by
  exact Related.finish ⟨congrArg early a,fun _ => a⟩ z e

theorem direct {b f : Bool} (a : p i = q j) (z : controls i w = controls j v)
    (e : snapshot (play g p w).words = snapshot (play h q v).words)
    (r : forget (play g p w).finish i = bitState b)
    (m : forget (play h q v).finish j = bitState f) : b = f := by
  have s := receiver a z e
  unfold early at s
  unfold forget at r m
  rw [r,m] at s
  cases b <;> cases f <;> simp_all [bitState]

theorem distinguish {k : ι} {b f : Bool} (a : p i = p k)
    (r : forget (play g p w).finish i = bitState b)
    (m : forget (play g p w).finish k = bitState f) (d : b ≠ f) :
    ∃ u ∈ w, u.drop i ≠ u.drop k := by
  apply Classical.byContradiction
  intro s
  have z : controls i w = controls k w := by
    rw [controls,controls,List.map_inj_left]
    intro u h
    have t : u.drop i = u.drop k := Classical.byContradiction (fun ne => s ⟨u,h,ne⟩)
    rw [t]
  exact d (direct a z rfl r m)

end Pinwheel.Collective.Flow.Horizon
