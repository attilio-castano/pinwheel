import Pinwheel.Collective.FlowMove

/-! Observing is a parallel operation. Add any number of passive listeners
to any program without changing the original five-phase execution,
including the transcript and both charges. -/
namespace Pinwheel.Collective.Flow.Tap

open Duplex
variable {ι ρ : Type} {g : List ι} {us : List ρ} {i : ι} {j : ρ}
  {p : States ι} {q : States ρ} {a : Action ι} {w : List (Action ι)}
  {f : ρ → Pair} {d : Nat → ρ → Pair} {k : Nat}

def group (g : List ι) (us : List ρ) := g.map Sum.inl ++ us.map Sum.inr

def attach (a : Action ι) (f : ρ → Pair) : Action (ι ⊕ ρ) :=
  ⟨Sum.elim a.offer (fun _ => .silent),Sum.elim a.drop f,a.keep⟩

def code (d : Nat → ρ → Pair) : Nat → List (Action ι) → List (Action (ι ⊕ ρ))
  | _, [] => []
  | k, a::w => attach a (d k) :: code d (k+1) w

def contacts (d : Nat → ρ → Pair) (j : ρ) :
    Nat → List (Action ι) → List Pair → List Contact
  | k, a::w, b::bs => ⟨b,a.keep,d k j⟩ :: contacts d j (k+1) w bs
  | _, _, _ => []

def bill (s : Phase) : List Contact → Nat
  | [] => 0
  | x::xs =>
    let t := update s x.answer x.keep x.listen
    (off t).toNat + bill t xs

def hear (b : Pair) (a : Action ι) (f : ρ → Pair) (q : States ρ) : States ρ :=
  fun j => update (q j) b a.keep (f j)

theorem duration : (code d k w).length = w.length := by
  induction w generalizing k
  · rfl
  rename_i a w ih
  rw [code,List.length_cons,List.length_cons,ih]

theorem active :
    offers (attach a f) (Sum.elim p q) (.inl i) = offers a p i := by
  rfl

theorem silent :
    offers (attach a f) (Sum.elim p q) (.inr j) = .silent := by
  change state (q j) .silent = .silent
  cases q j <;> rfl

theorem same :
    vote (group g us) (attach a f) (Sum.elim p q) = vote g a p := by
  simp [vote,group,List.any_map,Function.comp_def,active,silent]

theorem joint :
    next (group g us) (attach a f) (Sum.elim p q) =
    Sum.elim (next g a p) (hear (vote g a p) a f q) := by
  funext x
  rw [next,same]
  cases x <;> rfl

def extend (d : Nat → ρ → Pair) (k : Nat) (w : List (Action ι)) (q : States ρ)
    (z : Summary ι) : Summary (ι ⊕ ρ) :=
  ⟨Sum.elim z.finish (fun j => follow (q j) (contacts d j k w z.words)),
   z.words,Sum.elim z.relayHits (fun _ => 0),
   Sum.elim z.detectorHits (fun j => bill (q j) (contacts d j k w z.words))⟩

theorem execute : play (group g us) (Sum.elim p q) (code d k w) =
    extend d k w q (play g p w) := by
  induction w generalizing k p q
  · simp only [code,play,extend,contacts,follow,bill]
    congr 1 <;> funext i <;> cases i <;> rfl
  rename_i a w ih
  rw [code,play,joint,same,ih,play]
  simp only [extend,contacts,follow,bill]
  congr 1 <;> funext i <;> cases i <;> simp [payR,payD,joint,silent,active,hear]

def result (d : Nat → ρ → Pair) (k : Nat) (w : List (Action ι))
    (z : Report ι) : Report (ι ⊕ ρ) :=
  ⟨Sum.elim z.finish (fun j => hold (follow .live (contacts d j k w z.words))),
   z.words,Sum.elim z.offers (fun _ => 0),
   Sum.elim z.holds (fun j => bill .live (contacts d j k w z.words))⟩

variable {s : Pool ι} {z : Report ι}

theorem reports (y : Summary ι) :
    report (extend d k w (fun _ => .live) y) = result d k w (report y) := by
  simp only [extend,result,report]
  congr 1
  funext i
  cases i <;> rfl

theorem realizes (h : Realizes g s w z) :
    Realizes (group g us) (Sum.elim s (fun _ => .ready)) (code d k w) (result d k w z) := by
  intro r e
  let u : States ι := r ∘ Sum.inl
  have a : forget u = s := funext (fun i => congrFun e (.inl i))
  have p : r = Sum.elim u (fun _ => .live) := by
    funext x
    cases x
    · rfl
    rename_i j
    have v : hold (r (.inr j)) = .ready := congrFun e (.inr j)
    change r (.inr j) = .live
    cases e' : r (.inr j) <;> simp [e',hold] at v ⊢
  rw [p,execute,reports,h u a]

theorem seq {v : List (Action ι)} :
    code d k (w ++ v) = code d k w ++ code d (k+w.length) v := by
  induction w generalizing k
  · rfl
  rename_i a w ih
  rw [List.cons_append,code,code,List.cons_append,ih,List.length_cons]
  rw [show k+1+w.length = k+(w.length+1) by omega]

theorem valid (h : Valid w) : Valid (code d k w) := by
  induction w generalizing k
  · simp [code,Valid]
  rename_i a w ih
  rw [valid_cons] at h
  rw [code,valid_cons]
  refine ⟨?_,ih h.2⟩
  rcases h.1 with v|v
  · exact .inl v
  refine .inr ?_
  rintro (i|j)
  · exact v i
  intro e; contradiction

end Pinwheel.Collective.Flow.Tap
