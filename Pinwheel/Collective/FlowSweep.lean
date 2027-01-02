import Pinwheel.Collective.FlowRepair

/-! Fuse priority filters. Every rejected request has a surviving witness
under a local condition on triples and the order of the first two edges. -/
namespace Pinwheel.Collective.Flow.Sweep

open Admit (Graph Request)
open Repair (granted)

variable {n m i j k : Nat} {e d : Graph} {x y : Request} {w u v : List Graph}

def run (n : Nat) (w : List Graph) (x : Request) :=
  w.foldl (fun r e => granted n e r) x

def joint (w : List Graph) : Graph := fun j i => w.any (fun e => e j i)

def Fuses (n : Nat) (w : List Graph) :=
  ∀ (x : Request) (j : Nat), j < n → run n w x j = granted n (joint w) x j

def Shortcut (n : Nat) (w : List Graph) :=
  ∀ ⦃k i j⦄, k < i → i < j → j < n →
    ∀ ⦃u e v⦄, w = u ++ e::v → e j i = true → joint (u++[e]) i k = false →
      joint w i k = true → joint w j k = true

theorem win :
    granted n e x j = true ↔ j < n ∧ x j = true ∧
      ∀ i, granted n e x i = true → i < j → e j i = false := by
  simp only [granted,decide_eq_true_eq]
  exact Admit.maximal e _ n j

theorem cons : run n (e::w) x = run n w (granted n e x) := by
  rfl

theorem seq : run n (u++v) x = run n v (run n u x) := by
  exact List.foldl_append

theorem append : joint (u++v) j i = (joint u j i || joint v j i) := by
  simp [joint]

theorem first : joint (e::v) j i = (e j i || joint v j i) := by
  rfl

theorem remains (p : run n w x j = true) : x j = true := by
  induction w generalizing x
  · exact p
  rename_i e w ih
  exact (win.mp (ih p)).2.1

theorem apart (p : run n w x j = true) (q : run n w x i = true) (l : i < j) :
    joint w j i = false := by
  induction w generalizing x
  · rfl
  rename_i e w ih
  rw [cons] at p q
  rw [first,(win.mp (remains p)).2.2 i (remains q) l,ih p q]
  rfl

theorem refused (b : j < n) (r : x j = true) (z : granted n e x j = false) :
    ∃ i, i < j ∧ e j i = true ∧ granted n e x i = true := by
  rw [←Bool.not_eq_true,win] at z
  simp [b,r] at z
  grind

theorem cause (b : j < n) (r : x j = true) (z : run n w x j = false) :
    ∃ i u e v, i < j ∧ w = u ++ e::v ∧ e j i = true ∧ run n (u++[e]) x i = true := by
  induction w generalizing x
  · simp [run,r] at z
  rename_i d w ih
  cases h : granted n d x j
  · obtain ⟨i,l,t,a⟩ := refused b r h; exact ⟨i,[],d,w,l,rfl,t,a⟩
  obtain ⟨i,u,e,v,l,p,t,a⟩ := ih h z
  exact ⟨i,d::u,e,v,l,by rw [p]; rfl,t,a⟩

theorem kept (h : run n (u ++ e::v) x j = true) : run n (u++[e]) x j = true := by
  rw [show u++e::v = (u++[e])++v by simp,seq] at h
  exact remains h

theorem Shortcut.witness (s : Shortcut n w) (b : j < n) (r : x j = true)
    (z : run n w x j = false) :
    ∃ k, k < j ∧ run n w x k = true ∧ joint w j k = true := by
  induction j using Nat.strongRecOn
  rename_i j ih
  obtain ⟨i,u,e,v,l,p,t,a⟩ := cause b r z
  cases h : run n w x i
  · obtain ⟨k,q,c,d⟩ := ih i l (by omega) (remains a) h
    have g : run n (u++[e]) x k = true := kept (p ▸ c)
    exact ⟨k,by omega,c,s q l b p t (apart a g q) d⟩
  exact ⟨i,l,h,by simp [joint,p,t]⟩

theorem Shortcut.law (s : Shortcut n w) (b : j < n) :
    run n w x j = true ↔ x j = true ∧
      ∀ i, run n w x i = true → i < j → joint w j i = false := by
  constructor
  · exact fun p => ⟨remains p,fun _ => apart p⟩
  rintro ⟨r,h⟩
  apply Classical.byContradiction
  intro k
  obtain ⟨i,m,p,a⟩ := s.witness b r (by simpa using k)
  simp [h i p m] at a

theorem Shortcut.fuses (s : Shortcut n w) : Fuses n w := by
  intro x j b
  induction j using Nat.strongRecOn
  rename_i j ih
  apply Bool.eq_iff_iff.mpr
  rw [s.law b,win]
  grind

def three (k i j : Nat) : Request := fun a => a == k || a == i || a == j

def Triples (n : Nat) (w : List Graph) :=
  ∀ ⦃k i j⦄, k < i → i < j → j < n →
    run n w (three k i j) j = granted n (joint w) (three k i j) j

theorem safe (b : i < n) (r : x i = true) (p : ∀ k, k < i → x k = true → joint w i k = false) :
    run n w x i = true := by
  cases h : run n w x i
  · obtain ⟨k,u,d,v,l,t,a,c⟩ := cause b r h
    have m := p k l (remains c)
    simp [joint,t,a] at m
  rfl

theorem mid (l : i < j) (b : j < n) (d : joint w i k = false) :
    run n w (three k i j) i = true := by
  apply safe (by omega) (by simp [three])
  intro s z h
  simp [three] at h
  grind

theorem lost (l : i < j) (b : j < n) (t : e j i = true) (d : joint (u++[e]) i k = false) :
    run n (u++e::v) (three k i j) j = false := by
  rw [←Bool.not_eq_true]
  intro h
  have z := apart (kept h) (mid l b d) l
  simp [joint,t] at z

theorem found (q : k < i) (l : i < j) (b : j < n) (t : e i k = true) (d : e j k = false) :
    granted n e (three k i j) j = true := by
  have z : granted n e (three k i j) k = true := by
    apply win.mpr
    refine ⟨by omega,by simp [three],?_⟩
    intro s p m
    have a := (win.mp p).2.1
    simp [three] at a
    omega
  apply win.mpr
  refine ⟨b,by simp [three],?_⟩
  intro s p m
  obtain ⟨_,r,h⟩ := win.mp p
  simp [three] at r
  grind

theorem Triples.shortcut (h : Triples n w) : Shortcut n w := by
  intro k i j q l b u e v p t d a
  cases c : joint w j k
  · have z := h q l b
    rw [found q l b a c,p,lost l b t d] at z
    contradiction
  rfl

theorem Fuses.test (s : Fuses n w) : Triples n w := by
  exact fun _ _ _ _ _ b => s _ _ b

theorem criterion : Fuses n w ↔ Shortcut n w := by
  exact ⟨fun h => h.test.shortcut, Shortcut.fuses⟩

theorem complete : Fuses n w ↔ Triples n w := by
  exact ⟨Fuses.test,fun h => h.shortcut.fuses⟩

theorem two (l : i < j) (b : j < n) :
    run n w (Admit.both i j) j = !joint w j i := by
  have p : run n w (Admit.both i j) i = true := by
    apply safe (by omega) (by simp [Admit.both])
    intro s z h
    simp [Admit.both] at h
    omega
  cases a : joint w j i
  · apply safe b (by simp [Admit.both])
    intro s z h
    simp [Admit.both] at h
    grind
  change run _ _ _ _ = false
  rw [←Bool.not_eq_true]
  intro h
  simp [apart h p l] at a

theorem unique (h : ∀ x j, j < n → run n w x j = granted n e x j)
    (l : i < j) (b : j < n) : joint w j i = e j i := by
  have t := h (Admit.both i j) j b
  change _ = run n [e] (Admit.both i j) j at t
  simpa [two l b,joint] using t

theorem exists_pass :
    (∃ g, ∀ (x : Request) j, j < n → run n w x j = granted n g x j) ↔ Shortcut n w := by
  constructor
  · rintro ⟨g,h⟩
    intro k i j q l b u e v p t d a
    cases c : joint w j k
    · have z := h (three k i j) j b
      have y : g i k = true := (unique h q (by omega)).symm.trans a
      have r : g j k = false := (unique h (i:=k) (by omega) b).symm.trans c
      rw [found q l b y r,p,lost l b t d] at z
      contradiction
    rfl
  exact fun s => ⟨_,s.fuses⟩

end Pinwheel.Collective.Flow.Sweep
