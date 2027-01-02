import Pinwheel.Collective.RectangleReadout

/-! An independent pair can actually head the sorted roster. The prefix consumes a physical bit. -/
namespace Pinwheel.Collective.Rectangle

open Standings (Field Member Column)
open Checkpoint (Test Entry blocks slots tape passes status readMask yeses count)
variable {ι : Type} {g : List ι} {i : ι} {c a o v p : Field ι} {flags : List (Field ι)}
  {τ : ι → Box} {d n : Nat} {f : ι → Nat} {x y : Label} {ls : List (List Box)}
  {us : List (Column ι)} {u w : ι → List Test} {zs : List Nat}
variable {lhs rhs : List (Label → Bool)} {filt : ι → Label → Bool}

def firstCode (lhs : List (Label → Bool)) := (fun _ => true) :: lhs

def secondCode (rhs : List (Label → Bool)) := (fun _ => false) :: rhs

def key (lhs : List (Label → Bool)) (x : Label) := Radix.value (Listen.bits lhs x)

def addresses (g : List ι) (c a : Field ι) (f : ι → Nat) (x y : Nat) :=
  (∃ i, Member g c i ∧ a i = true ∧ f i = x) ∧
  (∃ i, Member g c i ∧ a i = true ∧ f i = y) ∧
  ∀ i, Member g c i → a i = true → f i = x ∨ f i ≤ y

theorem priority (e : lhs.length = rhs.length) :
    key (secondCode rhs) y < key (firstCode lhs) x := by
  have q := Radix.fits (Listen.bits rhs y)
  simp [key,firstCode,secondCode,Listen.bits,Radix.value,e] at q ⊢
  omega

theorem greatest {r : Nat} (h : zs.Pairwise (· > ·)) (a : r ∈ zs) (b : ∀ s ∈ zs, s ≤ r) :
    zs.headD 0 = r := by
  cases zs
  · simp at a
  rename_i v vs
  have t := b v List.mem_cons_self
  rcases List.mem_cons.mp a with w|w
  · exact w.symm
  exact False.elim ((Nat.not_lt.mpr t) ((List.pairwise_cons.mp h).1 r w))

theorem leading {r s : Nat} (h : zs.Pairwise (· > ·)) (a : r ∈ zs) (b : s ∈ zs)
    (lt : s < r) (u : ∀ v ∈ zs, v = r ∨ v ≤ s) :
    zs.headD 0 = r ∧ zs.tail.headD 0 = s := by
  have p := greatest h a fun v m => by have := u v m; omega
  refine ⟨p,?_⟩
  cases zs
  · simp at a
  rename_i v vs
  simp only [List.headD_cons] at p
  subst v
  apply greatest h.tail ((List.mem_cons.mp b).resolve_left (Nat.ne_of_lt lt))
  intro z t
  have q := (List.pairwise_cons.mp h).1 z t
  exact (u z (List.mem_cons_of_mem _ t)).resolve_left (Nat.ne_of_lt q)

theorem unpack (h : lhs.length = d) :
    Listen.encode d (key lhs x) = Listen.bits lhs x := by
  rw [←h,key]
  simpa [Listen.bits] using Listen.decode (bs:=Listen.bits lhs x)

theorem display (w : lhs.length = rhs.length) (e : lhs.length+1 = d)
    (fit : ∀ i, f i < 2^d)
    (u : addresses g c a f (key (firstCode lhs) x) (key (secondCode rhs) y)) :
    Shown d (firstCode lhs) (secondCode rhs) (Standings.roster g c a d f) x y := by
  have h := (Standings.loaded (g:=g) (c:=c) (a:=a) fit).order
  have p := leading h ((Standings.roster_mem fit).mpr u.1)
    ((Standings.roster_mem fit).mpr u.2.1) (priority w)
  have b : ∀ v ∈ Standings.roster g c a d f, v = key (firstCode lhs) x ∨
      v ≤ key (secondCode rhs) y := by
    intro v m
    obtain ⟨i,a,t,rfl⟩ := (Standings.roster_mem fit).mp m
    exact u.2.2 i a t
  rw [Shown,(p b).1,(p b).2]
  exact ⟨unpack e,unpack (by simp [secondCode,←w,e])⟩

end Pinwheel.Collective.Rectangle
