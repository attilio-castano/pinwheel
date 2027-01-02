import Pinwheel.Collective.FlowReturnLink

/-! Read a privately supplied column from each crew at a common address. Only the specification adds an extra voter. -/
namespace Pinwheel.Collective.Flow.Return

open Duplex Line

variable {g : List Nat} {p : States Nat} {i j m n k d : Nat}
  {x : Nat → Bool} {w : List (Action Nat)} {l r : List (Nat → Bool)}

/-- The virtual B voter has index n. Only actual crew indices are read. -/
def page (n : Nat) (selected : Bool) (x : Nat → Bool) : Action Nat :=
  ⟨fun i => if selected && i == n then .right else .silent,
   fun i => ⟨false,i != n && !x i⟩,Duplex.full⟩

def appear (m : Nat) : Action Nat :=
  ⟨fun i => if i == m then .left else .silent,
   fun i => ⟨i == m,false⟩,Duplex.full⟩

def directory (n : Nat) (g : List Nat) (l : List (Nat → Bool))
    (x : Nat → Bool) (r : List (Nat → Bool)) :=
  l.map (page n false) ++ page n true x :: (r.map (page n false) ++ g.map appear)

theorem page_ready (s : Bool) (live : p n = .live) :
    next (n::g) (page n s x) p n = .live := by
  simp [next,page,update,live]

theorem page_on (live : p i = .live) (key : i ≠ n) (arm : p n = .live) :
    next (n::g) (page n true x) p i = .live ↔ x i := by
  have y : (vote (n::g) (page n true x) p).right = true :=
    List.any_eq_true.mpr ⟨n,List.mem_cons_self,by simp [offers,page,state,off,arm]⟩
  simp only [next,live,update,y]
  simp [page,key]

theorem page_off (live : p i = .live) :
    next (n::g) (page n false x) p i = .live := by
  simp [next,page,update,live,vote,offers,state]

theorem appear_on (live : p i = .live) (key : i ∈ g) :
    next g (appear i) p i ≠ .live := by
  have y : (vote g (appear i) p).left = true :=
    List.any_eq_true.mpr ⟨i,key,by simp [offers,appear,state,off,live]⟩
  simp only [next,live,update,y]
  simp [appear]

theorem appear_off (live : p i = .live) (e : i ≠ m) :
    next g (appear m) p i = .live := by
  simp [next,update,live,appear,e]

theorem kept_pages (h : Kept w) : Kept (l.map (page n false) ++ w) := by
  intro a t
  rcases List.mem_append.mp t with y|y
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp y
    rfl
  exact h a y

theorem kept_turns {z : List Nat} : Kept (z.map appear) := by
  intro a t
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp t
  rfl

theorem appears {z : List Nat} (live : p i = .live) (key : i ∈ g) :
    date g p (z.map appear) i = z.idxOf i := by
  induction z generalizing p
  · rfl
  rename_i a z ih
  have h := kept_turns (z:=a::z)
  rw [List.map_cons,h.bill,List.idxOf_cons]
  by_cases e : a = i
  · subst a
    simp [appear_on live key]
  simp [appear_off live (Ne.symm e),beq_eq_false_iff_ne.mpr e,
    ih (appear_off live (Ne.symm e)),Nat.add_comm]

theorem after_pages (key : i ∈ g) (live : p i = .live) :
    date (n::g) p (r.map (page n false) ++ g.map appear) i = r.length + g.idxOf i := by
  induction r generalizing p
  · simp [appears live (List.mem_cons_of_mem n key)]
  rename_i y r ih
  have h := kept_pages (l:=y::r) (n:=n) (kept_turns (z:=g))
  simp only [List.map_cons,List.cons_append] at h ⊢
  rw [h.bill]
  simp only [page_off live,↓reduceIte,ih (page_off live),List.length_cons]
  omega

theorem kept_book : Kept (directory n g l x r) := by
  apply kept_pages
  intro a t
  rcases List.mem_cons.mp t with rfl|h
  · rfl
  exact kept_pages kept_turns a h

theorem address (key : i ∈ g) (ne : i ≠ n) (live : p i = .live) (arm : p n = .live) :
    date (n::g) p (directory n g l x r) i =
      if x i then l.length+1+r.length+g.idxOf i else l.length := by
  induction l generalizing p
  · have h := kept_book (n:=n) (g:=g) (l:=[]) (x:=x) (r:=r)
    simp only [directory,List.map_nil,List.nil_append] at h ⊢
    simp only [h.bill,page_on live ne arm]
    split
    · rename_i y
      rw [after_pages key ((page_on live ne arm).mpr y)]
      simp [Nat.add_assoc]
    · rfl
  rename_i y l ih
  have h := kept_book (n:=n) (g:=g) (l:=y::l) (x:=x) (r:=r)
  change Kept (page n false y :: directory n g l x r) at h
  change date (n::g) p (page n false y :: directory n g l x r) i = _
  rw [h.bill,if_pos (page_off live),ih (page_off live) (page_ready false arm),List.length_cons]
  split <;> omega

variable {delay : Nat → Nat}

/-- Priority order is the order of g. A final always-eligible crew can close the list. -/
def eligible (g : List Nat) (x : Nat → Bool) (j : Nat) :=
  ∃ i ∈ g, x i = true ∧ g.idxOf i = j

def rows (l r : List (Nat → Bool)) := l.length+1+r.length

def pulses (n : Nat) (g : List Nat) (l : List (Nat → Bool))
    (x : Nat → Bool) (r : List (Nat → Bool)) (delay : Nat → Nat) :=
  Signal.set g (Signal.label (n::g) (directory n g l x r)) delay

theorem lookup (reserved : n ∉ g) (wire : ∀ i ∈ g, delay i ≤ d) :
    Present d (pulses n g l x r delay) (rows l r + j) ↔ eligible g x j := by
  have eq (i : Nat) (key : i ∈ g) :
      Signal.label (n::g) (directory n g l x r) i = rows l r + j ↔
        x i = true ∧ g.idxOf i = j := by
    change date (n::g) initial _ i = _ ↔ _
    rw [address key (by rintro rfl; exact reserved key) rfl rfl]
    unfold rows
    cases t : x i <;> simp <;> omega
  constructor
  · rintro ⟨a,⟨i,key,e,_⟩,_⟩
    exact ⟨i,key,(eq i key).mp e⟩
  rintro ⟨i,key,t⟩
  exact ⟨delay i,⟨i,key,(eq i key).mpr t,rfl⟩,wire i key⟩

theorem assign (reserved : n ∉ g) (wire : ∀ i ∈ g, delay i ≤ d)
    (fallback : ∃ i ∈ g, x i = true) :
    ∃ k < g.length, Least (eligible g x) k ∧
      Pick true d (rows l r) (pulses n g l x r delay) k := by
  obtain ⟨i,key,yes⟩ := fallback
  obtain ⟨k,a⟩ := least (P:=eligible g x) (a:=g.idxOf i) ⟨i,key,yes,rfl⟩
  refine ⟨k,Nat.lt_of_le_of_lt (a.first ⟨i,key,yes,rfl⟩) (List.idxOf_lt_length_of_mem key),a,?_⟩
  constructor
  · exact (lookup reserved wire).mpr a.1
  intro j t e
  exact a.2 j t ((lookup reserved wire).mp e)

open Program.StreamingReady Pipeline

variable {a c t f δ : Nat} {lag : Nat → Nat} {p0 : Program}
  {h : Execution a p0} {pin : Nat → Nat → Bool}

/-- Assume the real crew detectors emit their specified dates. Connect
only those detectors, with no virtual transmitter at the adapter. -/
theorem call (reserved : n ∉ g) (wire : ∀ i ∈ g, delay i ≤ 8)
    (fallback : ∃ i ∈ g, x i = true)
    (dates : Signal.Pulses g pin (Signal.label (n::g) (directory n g l x r)) t 12 12)
    (inst : Adapter true h f) (clock : ∀ i, lag i ≤ c) (budget : c+δ ≤ 1)
    (start : f+2 = t+12*rows l r+8)
    (pins : Link h g pin delay lag (f+2) (12*g.length))
    (quiet : ∀ i ≥ f+2, (h.input i).command ≠ 3) :
    ∃ k < g.length, Least (eligible g x) k ∧
      ∀ (v m : Pair) (i j : Nat), (i=k → m.left ∧ m.right) → j < 12 →
        (Duplex.gate v m j || overlay h f δ i j) = Duplex.gate (addB v (i == k)) m j := by
  obtain ⟨k,len,b,pick⟩ := assign (l:=l) (r:=r) reserved wire fallback
  have use := pick.read (c:=c) (u:=8) (w:=12) (fits (by unfold Fits; omega))
  have z := pins.read dates wire (Nat.le_refl _) start
  refine ⟨k,len,b,?_⟩
  intro v m i j marks size
  apply inst.exact use clock budget _ (fun j e => quiet j (by omega)) marks size
  intro i e
  exact z i (by have := clock k; omega)

end Pinwheel.Collective.Flow.Return
