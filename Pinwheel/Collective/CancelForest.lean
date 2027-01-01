import Pinwheel.Collective.CancelPriority

/-! A list of current component names and a coloring certify which contacts can wait until the last slot. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}
  {es : List (ι × ι)} {rho : ι → ι → Nat}

structure Forest (ι : Type) where
  marks : List ι
  root : ι → ι
  color : ι → Bool
  word : List (Action ι)

structure Valid (xs : List ι) (rho : ι → ι → Nat) (es : List (ι × ι)) (p : Forest ι) : Prop where
  nod : p.marks.Nodup
  live : ∀ i ∈ xs, p.root i ∈ p.marks
  exacts : ∀ i ∈ p.marks, i ∈ xs ∧ p.root i = i
  connects : ∀ i j, hasEdge es i j → p.root i = p.root j
  paint : ∀ i j, hasEdge es i j →
    time p.word i j < p.word.length ∨ p.color i ≠ p.color j
  priority : respects xs rho es p.word
  cost : p.word.length + xs.length = es.length + p.marks.length
  masks : duels p.word

def start (xs : List ι) : Forest ι := ⟨xs,id,fun _ => false,[]⟩

variable {p : Forest ι}

theorem initial (nod : xs.Nodup) (rho : ι → ι → Nat) : Valid xs rho [] (start xs) := by
  refine ⟨nod,fun i m => m,fun i h => ⟨h,rfl⟩,?_,?_,?_,by simp [start],?_⟩
  all_goals simp [hasEdge,respects,duels,start]

theorem unchanged_root (same : p.root x = p.root y) (separate : p.root a ≠ p.root b) :
    ¬ names a b x y := by
  unfold names
  grind

theorem Valid.late (h : Valid xs rho es p) (separate : p.root a ≠ p.root b) :
    respects xs rho ((a,b)::es) p.word := by
  intro x y z d xy xz yz order
  have link (i j : ι) (m : hasEdge ((a,b)::es) i j) :
      p.root i = p.root j ∨ names a b i j :=
    (add_edge.mp m).symm.imp_left (h.connects i j)
  have l := link x y xy
  have r := link x z xz
  have t := link y z yz
  have ⟨_,_,_,ne,lx,ly⟩ := d
  have s : p.root x = p.root y ∧ p.root x = p.root z ∧ p.root y = p.root z := by
    unfold names at *
    grind
  exact h.priority x y z d
    ((add_edge.mp xy).resolve_left (unchanged_root s.1 separate))
    ((add_edge.mp xz).resolve_left (unchanged_root s.2.1 separate))
    ((add_edge.mp yz).resolve_left (unchanged_root s.2.2 separate)) order

variable [DecidableEq ι]

def fuse (p : Forest ι) (a b : ι) : Forest ι where
  marks := p.marks.erase (p.root b)
  root i := if p.root i = p.root b then p.root a else p.root i
  color i := if p.root i = p.root b ∧ p.color a = p.color b then !p.color i else p.color i
  word := p.word

def emit (p : Forest ι) (a b : ι) : Forest ι :=
  {p with word := single a b :: p.word}

theorem recolor (e : p.root i = p.root j) (d : p.color i ≠ p.color j) :
    (fuse p a b).color i ≠ (fuse p a b).color j := by
  simp only [fuse,e]
  split <;> simp [d]

theorem opposite (separate : p.root a ≠ p.root b) :
    (fuse p a b).color a ≠ (fuse p a b).color b := by
  simp [fuse,separate]
  cases p.color a <;> cases p.color b <;> decide +kernel

theorem Valid.fuse (h : Valid xs rho es p) (left : a ∈ xs) (right : b ∈ xs)
    (sep : p.root a ≠ p.root b) : Valid xs rho ((a,b)::es) (Cancel.fuse p a b) := by
  refine ⟨h.nod.erase _,?_,?_,?_,?_,h.late sep,?_,h.masks⟩
  · intro i m
    simp only [Cancel.fuse]
    split
    · exact (List.mem_erase_of_ne sep).mpr (h.live a left)
    rename_i ne
    exact (List.mem_erase_of_ne ne).mpr (h.live i m)
  · intro i m
    obtain ⟨mem,eq⟩ := h.exacts i (List.erase_subset m)
    have no : i ≠ p.root b := fun e => h.nod.not_mem_erase (e ▸ m)
    exact ⟨mem,by simp [Cancel.fuse,eq,no]⟩
  · intro i j e
    rcases add_edge.mp e with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|t
    · simp [Cancel.fuse]
    · simp [Cancel.fuse]
    simp only [Cancel.fuse,h.connects _ _ t]
  · intro i j e
    rcases add_edge.mp e with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|t
    · exact .inr (opposite sep)
    · exact .inr (opposite sep).symm
    exact (h.paint _ _ t).imp_right (recolor (h.connects _ _ t))
  simp only [Cancel.fuse,List.length_erase_of_mem (h.live b right),List.length_cons]
  have := h.cost
  have := List.length_pos_of_mem (h.live b right)
  omega

theorem Valid.emit (h : Valid xs rho es p) (s : symmetric rho) (ne : a ≠ b)
    (o : sorted rho ((a,b)::es)) (eq : p.root a = p.root b) :
    Valid xs rho ((a,b)::es) (Cancel.emit p a b) := by
  refine ⟨h.nod,h.live,h.exacts,?_,?_,h.priority.prepend ne s o,?_,?_⟩
  · intro i j e
    rcases add_edge.mp e with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|key
    · exact eq
    · exact eq.symm
    exact h.connects i j key
  · intro i j e
    change time (single a b::p.word) i j < (single a b::p.word).length ∨ p.color i ≠ p.color j
    rw [time,List.length_cons]
    split
    · exact .inl (Nat.zero_lt_succ _)
    rename_i miss
    have key := (add_edge.mp e).resolve_left (mt (contact ne).mpr miss)
    exact (h.paint _ _ key).imp_left Nat.succ_lt_succ
  · have := h.cost
    simp [Cancel.emit]
    omega
  intro u m
  rcases List.mem_cons.mp m with rfl|t
  · exact ⟨_,rfl⟩
  exact h.masks u t

end Pinwheel.Collective.Cancel
