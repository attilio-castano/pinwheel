import Pinwheel.Collective.FlowFolded

/-! Two variable drives are necessary in every nonfinal slot at capacity.
Changing offers earlier, without changing public votes, cannot help
when every receiver has fixed controls and a fixed starting state. -/
namespace Pinwheel.Collective.Flow.Horizon

open Duplex

variable {ι α : Type} {p : States ι} {w v : List (Action ι)} {g : List ι}
  {x y : Pair} {u z l : List Pair} {i : ι} {j t : Nat}
  {src : List α} {f : α → List (Action ι)}

def signal (w : List (Action ι)) (i : ι) (j : Nat) :=
  ((w[j]?).map (fun a => a.offer i)).getD Offer.silent

def Covers (g : List ι) (p : States ι) (f : α → List (Action ι)) (src : List α) (t : Nat) :=
  ∀ a ∈ alphabet t, ∃ r ∈ src, snapshot (play g p (f r)).words = a

def Uniform (f : α → List (Action ι)) (src : List α) :=
  ∀ a ∈ src, ∀ b ∈ src, ∀ i, controls i (f a) = controls i (f b)

theorem onto {tag : α → Option (List Pair)}
    (s : src.length = size t) (inj : (src.map tag).Nodup)
    (valid : ∀ a ∈ src, tag a ∈ alphabet t) :
    ∀ q ∈ alphabet t, ∃ a ∈ src, tag a = q := by
  intro q m
  rw [←List.mem_map]
  apply Classical.byContradiction
  intro missing
  have h := List.nodup_cons.mpr ⟨missing,inj⟩
  have z : q :: src.map tag ⊆ alphabet t := by
    refine List.cons_subset.mpr ⟨m,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact valid x hx
  have e := h.length_le_of_subset z
  simp [size_eq,s] at e
  omega

theorem exhaustive {ρ : Type} {r : ρ → ι} {out : α → ρ → Bool}
    (n : src.Nodup) (s : src.length = size t)
    (d : ∀ a ∈ src, (f a).length = t)
    (k : Uniform f src)
    (b : ∀ a ∈ src, ∀ i, forget (play g p (f a)).finish (r i) = bitState (out a i))
    (u : ∀ a ∈ src, ∀ x ∈ src, out a = out x → a = x) :
    Covers g p f src t := by
  let tag := fun x => snapshot (play g p (f x)).words
  have inject : (src.map tag).Nodup := by
    apply Crossing.image n
    intro x hx y hy e
    apply u x hx y hy
    funext i
    exact direct rfl (k x hx y hy (r i)) e (b x hx i) (b y hy i)
  apply onto s inject
  intro x hx
  have e := label (play g p (f x)).words
  rwa [Duplex.size,d x hx] at e

theorem locate (a : snapshot l = some u) :
    ∃ x : Pair, ∃ v, l = u ++ x::v ∧ x.left = true := by
  induction l generalizing u
  · simp [snapshot] at a
  rename_i x l ih
  rw [snapshot] at a
  cases k : snapshot l
  · simp [k] at a
    exact ⟨x,l,by rw [a.2]; rfl,a.1⟩
  rename_i z
  simp [k] at a
  obtain ⟨y,v,e,b⟩ := ih k
  exact ⟨y,v,by rw [←a,e]; rfl,b⟩

theorem fork {r : List Pair} (c : ∀ i, controls i w = controls i v)
    (a : (play g p w).words = u ++ x::l)
    (b : (play g p v).words = u ++ y::r) :
    ∃ q : States ι, ∃ m n : Action ι,
      vote g m q = x ∧ vote g n q = y ∧
      (∀ i, signal w i u.length = m.offer i) ∧
      (∀ i, signal v i u.length = n.offer i) := by
  induction u generalizing p w v
  · cases w
    · contradiction
    cases v
    · contradiction
    rename_i m w n v
    exact ⟨p,m,n,(List.cons.inj a).1,(List.cons.inj b).1,fun _ => rfl,fun _ => rfl⟩
  rename_i z u ih
  cases w
  · contradiction
  cases v
  · contradiction
  rename_i m w n v
  simp only [play,List.cons_append,List.cons.injEq] at a b
  simp only [controls,List.map_cons,List.cons.injEq,Prod.mk.injEq] at c
  have e : next g m p = next g n p := by
    funext i
    rw [next,next,a.1,b.1,(c i).1.1,(c i).1.2]
  rw [←e] at b
  exact ih (fun i => (c i).2) a.2 b.2

theorem source {a b : Action ι} {o : Offer}
    (h : (g.any fun i => offers a p i == o) = false)
    (m : (g.any fun i => offers b p i == o) = true) :
    ∃ i ∈ g, a.offer i ≠ b.offer i ∧ offers b p i = o := by
  obtain ⟨i,m,k⟩ := List.any_eq_true.mp m
  refine ⟨i,m,?_,beq_iff_eq.mp k⟩
  intro e
  have a' : offers a p i = offers b p i := by rw [offers,offers,e]
  have z : (g.any fun i => offers a p i == o) = true := List.any_eq_true.mpr ⟨i,m,by rwa [a']⟩
  rw [h] at z
  contradiction

theorem Covers.both (h : Covers g p f src t) (k : Uniform f src) (e : u.length+1 < t) :
    ∃ a ∈ src, ∃ b ∈ src, ∃ i ∈ g, ∃ j ∈ g, i ≠ j ∧
      signal (f a) i u.length ≠ signal (f b) i u.length ∧
      signal (f a) j u.length ≠ signal (f b) j u.length ∧
      (play g p (f a)).words.take u.length = u ∧ (play g p (f b)).words.take u.length = u := by
  have valid (x : Pair) : some (u ++ [x]) ∈ alphabet t := available.mpr (by simpa using e)
  obtain ⟨a,ha,r⟩ := h _ (valid empty)
  obtain ⟨b,hb,s⟩ := h _ (valid ⟨true,true⟩)
  obtain ⟨x,l,r,_⟩ := locate r
  obtain ⟨y,z,s,_⟩ := locate s
  rw [List.append_assoc] at r s
  obtain ⟨q,m,n,c,d,v,w⟩ := fork (k a ha b hb) r s
  obtain ⟨i,hi,di,oi⟩ := source (g:=g) (a:=m) (b:=n) (p:=q) (o:=.left)
    (congrArg Pair.left c) (congrArg Pair.left d)
  obtain ⟨j,hj,dj,oj⟩ := source (g:=g) (a:=m) (b:=n) (p:=q) (o:=.right)
    (congrArg Pair.right c) (congrArg Pair.right d)
  refine ⟨a,ha,b,hb,i,hi,j,hj,?_,?_,?_,?_,?_⟩
  · intro eq; rw [eq,oj] at oi; contradiction
  · rwa [v,w]
  · rwa [v,w]
  · simp [r]
  simp [s]

theorem unmarked (e : u.length = t+1) (a : snapshot u = none) :
    ∃ v : List Pair, ∃ x : Pair, u = v ++ [x] ∧ v.length = t ∧ x.left = false := by
  have h : u ≠ [] := by intro k; simp [k] at e
  let x := u.getLast h
  have b : u = u.dropLast ++ [x] := (List.dropLast_concat_getLast h).symm
  refine ⟨u.dropLast,x,b,by simp [e],?_⟩
  rw [b,extendsAt] at a
  cases y : x.left
  · rfl
  simp [snapshot,y] at a

theorem Covers.final (h : Covers g p f src (t+1)) (k : Uniform f src)
    (d : ∀ a ∈ src, (f a).length = t+1) :
    ∃ a ∈ src, ∃ b ∈ src, ∃ i ∈ g, signal (f a) i t ≠ signal (f b) i t ∧
      (play g p (f a)).words.take t = (play g p (f b)).words.take t := by
  obtain ⟨a,ha,r⟩ := h _ (blank _)
  obtain ⟨u,x,w,e,z⟩ := unmarked (by rw [Duplex.size,d a ha]) r
  obtain ⟨b,hb,s⟩ := h (some u) (available.mpr (by omega))
  obtain ⟨y,v,s,l⟩ := locate s
  obtain ⟨q,m,n,c,j,left,right⟩ := fork (k a ha b hb) w s
  obtain ⟨i,hi,di,_⟩ := source (g:=g) (a:=m) (b:=n) (p:=q) (o:=.left)
    ((congrArg Pair.left c).trans z) ((congrArg Pair.left j).trans l)
  refine ⟨a,ha,b,hb,i,hi,?_,?_⟩
  · rwa [←e,left,right]
  rw [w,s,←e]
  simp

end Pinwheel.Collective.Flow.Horizon
