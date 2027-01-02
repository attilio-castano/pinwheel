import Pinwheel.Collective.FlowDrivers

/-! Replay a hypothetical word at a receiver. At maximum capacity
the early bits distinguish all distinct snapshots, even on words
which the installation never actually transmits. -/
namespace Pinwheel.Collective.Flow.Rigid

open Duplex
open Horizon (early snapshot Related)

variable {ι ρ : Type} {t j k n : Nat} {c d : Nat → Pair} {D : ρ → Nat → Pair}
  {x y : Pair} {u v w : List Pair} {s r : Phase}

def sheet (c d : Nat → Pair) : Nat → Nat → List (Pair × Pair)
  | _, 0 => []
  | k, n+1 => (c k,d k) :: sheet c d (k+1) n

def run (c d : Nat → Pair) : Nat → Phase → List Pair → Phase
  | _, s, [] => s
  | k, s, x::xs => run c d (k+1) (update s x (c k) (d k)) xs

def bit (c d : Nat → Pair) (u : List Pair) := early (run c d 0 .live u)

def Direct (c : Nat → Pair) (D : ρ → Nat → Pair) (u : List Pair) :=
  ∀ i, hold (run c (D i) 0 .live u) ≠ .late

structure Full (t : Nat) (c : Nat → Pair) (D : ρ → Nat → Pair) : Prop where
  test : ∀ u v : List Pair, u.length = t → v.length = t → snapshot u ≠ snapshot v →
    ∃ i, bit c (D i) u ≠ bit c (D i) v
  close : ∀ u : List Pair, u.length+1 = t → ∃ b : Bool, Direct c D (u ++ [⟨true,b⟩])

theorem append : run c d k s (u ++ v) = run c d (k+u.length) (run c d k s u) v := by
  induction u generalizing k s
  · rfl
  rename_i x u ih
  rw [List.cons_append,run,run,ih,List.length_cons]
  rw [show k+1+u.length = k+(u.length+1) by omega]

theorem hypothetical (a : Related u s r) (e : snapshot u = snapshot v)
    (n : u.length = v.length) : early (run c d k s u) = early (run c d k r v) := by
  induction u generalizing v k s r
  · cases v
    · exact a.1
    simp at n
  rename_i x u ih
  cases v
  · simp at n
  rename_i y v
  rw [run,run]
  exact ih (a.advance e) (Horizon.decompose e).1 (by simpa using n)

theorem replay {g : List ι} {p : States ι} {i : ι} {l : List (Action ι)}
    (a : Horizon.controls i l = sheet c d k l.length) :
    run c d k (p i) (play g p l).words = (play g p l).finish i := by
  induction l generalizing p k
  · rfl
  rename_i x l ih
  simp only [Horizon.controls,List.length_cons,List.map_cons,sheet,List.cons.injEq,Prod.mk.injEq] at a
  simp only [play,run]
  rw [←ih (p:=next g x p) a.2]
  rw [next,a.1.1,a.1.2]

open Horizon (Installation Registers alphabet)

variable {α : Type} {ι' : α → Type} {src : List α}
  {F : (a : α) → Installation (ι' a) ρ} {out : α → ρ → Bool}

def Template (F : (a : α) → Installation (ι' a) ρ) (src : List α)
    (c : Nat → Pair) (D : ρ → Nat → Pair) :=
  ∀ a ∈ src, ∀ i, (F a).start ((F a).port i) = .live ∧
    Horizon.controls ((F a).port i) (F a).code = sheet c (D i) 0 (F a).code.length

theorem Template.actual (h : Template F src c D) (b : Registers F src out) {a : α}
    (e : a ∈ src) (i : ρ) :
    hold (run c (D i) 0 .live (F a).report.words) = bitState (out a i) := by
  obtain ⟨s,d⟩ := h a e i
  rw [←s,Installation.report,replay d]
  exact b a e i

theorem Template.project (h : Template F src c D) (b : Registers F src out) {a : α}
    (e : a ∈ src) (i : ρ) (w : snapshot u = snapshot (F a).report.words)
    (l : u.length = (F a).code.length) : bit c (D i) u = !out a i := by
  rw [bit,hypothetical (r:=.live) ⟨rfl,fun _ => rfl⟩ w (by rw [Installation.report,Duplex.size,l])]
  rw [early,h.actual b e i]
  cases out a i <;> rfl

theorem Template.exhaust (h : Template F src c D) (b : Registers F src out)
    (n : src.Nodup) (s : src.length = Horizon.size t) (d : ∀ a ∈ src, (F a).code.length = t)
    (inj : ∀ a ∈ src, ∀ z ∈ src, out a = out z → a = z) :
    ∀ q ∈ alphabet t, ∃ a ∈ src, snapshot (F a).report.words = q := by
  let tag := fun a => snapshot (F a).report.words
  have inject : (src.map tag).Nodup := by
    apply Crossing.image n
    intro a ha z hz eq
    apply inj a ha z hz
    funext i
    have l : (F a).report.words.length = (F a).code.length := Duplex.size ..
    have k := h.project b ha i rfl l
    rw [h.project b hz i eq (by rw [l,d a ha,d z hz])] at k
    simpa using k.symm
  apply Horizon.onto s inject
  intro x hx
  have e := Horizon.label (F x).report.words
  rwa [Installation.report,Duplex.size,d x hx] at e

theorem Template.full (h : Template F src c D) (b : Registers F src out)
    (n : src.Nodup) (s : src.length = Horizon.size t) (d : ∀ a ∈ src, (F a).code.length = t)
    (inj : ∀ a ∈ src, ∀ z ∈ src, out a = out z → a = z) : Full t c D := by
  have cover := h.exhaust b n s d inj
  constructor
  · intro u v lu lv diff
    obtain ⟨a,ha,ea⟩ := cover _ (lu ▸ Horizon.label u)
    obtain ⟨z,hz,ez⟩ := cover _ (lv ▸ Horizon.label v)
    apply Classical.byContradiction
    intro bad
    have eq : out a = out z := by
      funext i
      have e : bit c (D i) u = bit c (D i) v := Classical.byContradiction (fun neq => bad ⟨i,neq⟩)
      rw [h.project b ha i ea.symm (lu.trans (d a ha).symm),
      h.project b hz i ez.symm (lv.trans (d z hz).symm)] at e
      simpa using e
    have j := inj a ha z hz eq
    subst z
    exact diff (ea.symm.trans ez)
  intro u l
  obtain ⟨a,ha,e⟩ := cover (some u) (Horizon.available.mpr (by omega))
  obtain ⟨x,v,w,r⟩ := Horizon.locate e
  have k := congrArg List.length w
  simp only [Installation.report,Duplex.size,d a ha,List.length_append,List.length_cons] at k
  have empty : v = [] := List.length_eq_zero_iff.mp (by omega)
  subst v
  have eq : (F a).report.words = u ++ [⟨true,x.right⟩] := by rw [w,←r]
  refine ⟨x.right,?_⟩
  intro i
  rw [←eq,h.actual b ha]
  cases out a i <;> decide +kernel

end Pinwheel.Collective.Flow.Rigid
