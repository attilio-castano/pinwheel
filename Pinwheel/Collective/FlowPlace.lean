import Pinwheel.Collective.FlowHorizonTap

/-! Co-locate listeners on sites with their own offers.
A change of listening role at any site is harmless for public votes
and relay charges as soon as the site has no strictly later offers.
Measure detector charges locally, without assuming ordered contacts. -/
namespace Pinwheel.Collective.Flow.Place

open Duplex

variable {ι ρ : Type} {g : List ι} {us : List ρ} {a b : Action ι} {w v : List (Action ι)}
  {p q : States ι} {s : States ρ} {i : ι} {j : ρ}

def Needed (w : List (Action ι)) (i : ι) := ∃ u ∈ w, u.offer i ≠ .silent

def Agree (w : List (Action ι)) (p q : States ι) :=
  ∀ i, Needed w i → p i = q i

def Fits : List (Action ι) → List (Action ι) → Prop
  | [], [] => True
  | a::w, b::v => a.offer = b.offer ∧ a.keep = b.keep ∧
      (∀ i, Needed w i → a.drop i = b.drop i) ∧ Fits w v
  | _, _ => False

theorem Needed.cons (h : Needed w i) : Needed (a::w) i := by
  obtain ⟨u,m,n⟩ := h
  exact ⟨u,List.mem_cons_of_mem _ m,n⟩

theorem Fits.current (h : Fits (a::w) (b::v)) (e : Agree (a::w) p q) :
    offers a p = offers b q := by
  rw [Fits] at h
  funext i
  unfold offers
  rw [←h.1]
  by_cases x : a.offer i = .silent
  · rw [x]; cases p i <;> cases q i <;> rfl
  rw [e i ⟨a,List.mem_cons_self,x⟩]

theorem Fits.same (h : Fits (a::w) (b::v)) (e : Agree (a::w) p q) :
    vote g a p = vote g b q := by
  rw [vote,vote,h.current e]

theorem Fits.advance (h : Fits (a::w) (b::v)) (e : Agree (a::w) p q) :
    Agree w (next g a p) (next g b q) := by
  intro i hi
  rw [next,next,h.same e,e i hi.cons]
  rw [Fits] at h
  rw [h.2.1,h.2.2.1 i hi]

theorem Fits.trace (h : Fits w v) (e : Agree w p q) :
    (play g p w).words = (play g q v).words ∧
    (play g p w).relayHits = (play g q v).relayHits := by
  induction w generalizing v p q
  · cases v
    · exact ⟨rfl,rfl⟩
    contradiction
  rename_i a w ih
  cases v
  · contradiction
  rename_i b v
  have k := h.advance (g:=g) e
  obtain ⟨d,r⟩ := ih h.2.2.2 k
  simp only [play,h.same e,d,r,true_and]
  unfold payR
  rw [h.current e]

theorem Fits.place (h : Fits w v) :
    (play g p w).words = (play g p v).words ∧
    (play g p w).relayHits = (play g p v).relayHits := by
  exact h.trace (fun _ _ => rfl)

theorem needed_append {u : List (Action ι)} :
    Needed (w ++ u) i ↔ Needed w i ∨ Needed u i := by
  simp [Needed]
  grind

theorem fits_append {w' v' : List (Action ι)} (e : w.length = v.length) :
    Fits (w ++ w') (v ++ v') ↔ Fits w v ∧ Fits w' v' ∧
      ∀ i, Needed w' i → Horizon.controls i w = Horizon.controls i v := by
  induction w generalizing v
  · cases v <;> simp_all [Fits,Horizon.controls]
  rename_i a w ih
  cases v
  · simp at e
  rename_i b v
  simp only [List.length_cons,Nat.succ.injEq] at e
  simp only [List.cons_append,Fits,ih e,needed_append,Horizon.controls,List.map_cons,
    List.cons.injEq,Prod.mk.injEq]
  grind

theorem private_trace {l : List (Action ρ)}
    (e : p i = s j) (x : Horizon.controls i w = Horizon.controls j l)
    (y : (play g p w).words = (play us s l).words) :
    (play g p w).finish i = (play us s l).finish j ∧
    (play g p w).detectorHits i = (play us s l).detectorHits j := by
  induction w generalizing l p s
  · cases l
    · exact ⟨e,rfl⟩
    simp [Horizon.controls] at x
  rename_i a w ih
  cases l
  · simp [Horizon.controls] at x
  rename_i b l
  simp only [Horizon.controls,List.map_cons,List.cons.injEq,Prod.mk.injEq] at x
  simp only [play,List.cons.injEq] at y
  have h : next g a p i = next us b s j := by rw [next,next,e,x.1.1,x.1.2,y.1]
  obtain ⟨f,d⟩ := ih h x.2 y.2
  simp only [play,payD,f,h,d,and_self]

variable {k : Nat} {d : Nat → ι → Pair}

def put (d : Nat → ι → Pair) : Nat → List (Action ι) → List (Action ι)
  | _, [] => []
  | k, a::w => {a with drop := d k} :: put d (k+1) w

def revised (d : Nat → ι → Pair) (k : Nat) (w : List (Action ι)) (p : States ι)
    (z : Summary ι) : Summary ι :=
  ⟨fun i => follow (p i) (Tap.contacts d i k w z.words),z.words,z.relayHits,
   fun i => Tap.bill (p i) (Tap.contacts d i k w z.words)⟩

theorem duration : (put d k w).length = w.length := by
  induction w generalizing k
  · rfl
  rename_i a w ih
  rw [put,List.length_cons,ih,List.length_cons]

theorem same_controls :
    Horizon.controls i (put d k w) = Horizon.controls (.inr i) (Tap.code d k w) := by
  induction w generalizing k
  · rfl
  rename_i a w ih
  rw [put,Tap.code,Horizon.controls,Horizon.controls,List.map_cons,List.map_cons,
    ←Horizon.controls,←Horizon.controls,ih]
  rfl

theorem Fits.execute (h : Fits w (put d k w)) :
    play g p (put d k w) = revised d k w p (play g p w) := by
  have e := h.place (g:=g) (p:=p)
  have x (i : ι) := private_trace (s:=Sum.elim p p) (p:=p) (g:=g) (us:=Tap.group g g)
    (i:=i) (j:=.inr i) rfl (same_controls (d:=d) (k:=k) (w:=w))
    (by rw [Tap.execute,e.1.symm]; rfl)
  simp only [Tap.execute,Tap.extend,Sum.elim_inr] at x
  unfold revised
  rw [← show (play g p (put d k w)).finish = _ from funext (fun i => (x i).1),
    ← show (play g p (put d k w)).detectorHits = _ from funext (fun i => (x i).2),e.1,e.2]

theorem deadline (c : ι → Nat)
    (past : ∀ j (h : j < w.length), ∀ i, c i < k+j → w[j].offer i = .silent)
    (before : ∀ j (h : j < w.length), ∀ i, k+j < c i → w[j].drop i = d (k+j) i) :
    Fits w (put d k w) := by
  induction w generalizing k
  · trivial
  rename_i a w ih
  rw [put,Fits]
  refine ⟨rfl,rfl,?_,ih ?_ ?_⟩
  · rintro i ⟨u,m,f⟩
    obtain ⟨j,h,rfl⟩ := List.getElem_of_mem m
    have x : k < c i := by
      apply Nat.lt_of_not_ge
      intro y
      exact f (past (j+1) (by simpa using h) i (by omega))
    exact before 0 (by simp) i x
  · intro j h i r
    exact past (j+1) (by simpa using h) i (by omega)
  intro j h i r
  have e := before (j+1) (by simpa using h) i (by omega)
  simpa [Nat.add_assoc,Nat.add_comm 1] using e

theorem valid : Valid (put d k w) ↔ Valid w := by
  induction w generalizing k
  · rfl
  rename_i a w ih
  rw [put,valid_cons,valid_cons,ih]
  rfl

theorem initial_unique (e : forget p = forget initial) : p = initial := by
  funext i
  have h : hold (p i) = .ready := congrFun e i
  change p i = .live
  cases a : p i <;> simp [a,hold] at h ⊢

theorem Fits.realizes (h : Fits w (put d k w)) :
    Realizes g (forget initial) (put d k w)
      (report (revised d k w initial (play g initial w))) := by
  intro p e
  rw [initial_unique e,h.execute]

open Horizon (Address panel Aligned reading snapshot pos side record held)
open Screen (enroll nobody)

variable {t : Nat} {f : ι → Address t}

theorem Fits.monitor (h : Fits w (put (panel f) 0 w))
    (a : Aligned w (play g initial w).words) :
    Moves g (forget initial) (put (panel f) 0 w)
      (enroll (fun i => reading t (snapshot (play g initial w).words) (f i))) := by
  refine ⟨_,h.realizes,?_⟩
  funext i
  simp only [report,revised,forget,initial,a.followed,show hold .live = .ready by rfl]
  have r := record (k:=0) (i:=pos (f i)) (d:=side (f i)) (xs:=(play g initial w).words)
  rw [Nat.zero_add] at r
  rw [r]
  simp [enroll,Screen.showAt,nobody]
  cases f i <;> simp [side,pos,reading,held,Horizon.sample] <;> grind

end Pinwheel.Collective.Flow.Place
