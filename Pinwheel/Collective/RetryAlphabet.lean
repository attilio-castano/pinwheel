import Pinwheel.Collective.RetryLaw

/-! Every finite set of legal requests has one common duration
and offset. The two neutral blocks have determinant one. -/
namespace Pinwheel.Collective.Retry

open Feedback (Below)

structure Request (k : Nat) where
  yes : Map k
  veto : Map k
  first : Price k
  second : Price k

def legal (o : Request k) := Permitted o.yes o.veto o.first o.second

def Code (o : Request k) (n h : Nat) :=
  ∃ u v, Below u v ∧ u.length = n ∧
    Pays u h o.yes o.first ∧ Pays v h o.veto o.second

variable {k n m c h : Nat} {u v : List Bool} {b : Int}
variable {x : Price k} {f : Map k} {o : Request k}

private theorem basis (k n b : Int) :
    let a := k*n-(k+1)*b
    let d := k*b-(k-1)*n
    k*a+(k+1)*d = n ∧ (k-1)*a+k*d = b := by
  grind

def blocks (k n : Nat) (b : Int) := k*(n : Int)-((k : Int)+1)*b

def turns (k n : Nat) (b : Int) := k*b-((k : Int)-1)*n

def width (k a d : Nat) := k*a+(k+1)*d

def base (k a d : Nat) := (k-1)*a+k*d

def Covers (o : Request k) (a d : Nat) :=
  ∀ i j, a ≤ i → d ≤ j → Code o (width k i j) (base k i j)

theorem pad (hk : 3 ≤ k) {i j : Nat} (room : (blocks k n b).toNat ≤ i)
    (money : (turns k n b).toNat ≤ j) :
    ∃ m c, Fill k m c ∧ n+m = width k i j ∧ b+c = (base k i j : Int) := by
  let a := ((i : Int)-blocks k n b).toNat
  let d := ((j : Int)-turns k n b).toNat
  have left : (a : Int) = i-blocks k n b := by unfold a; omega
  have right : (d : Int) = j-turns k n b := by unfold d; omega
  have eq : (k : Int)*blocks k n b+((k : Int)+1)*turns k n b = n ∧
      ((k : Int)-1)*blocks k n b+(k : Int)*turns k n b = b := basis k n b
  refine ⟨width k a d,base k a d,(fill_iff hk).mpr ⟨a,d,rfl,rfl⟩,?_,?_⟩
  · apply Int.natCast_inj.mp
    simp only [width,Int.natCast_add,Int.natCast_mul,Int.natCast_one,left,right]
    grind
  simp only [base,Int.natCast_add,Int.natCast_mul,Int.natCast_sub (by omega : 1 ≤ k),
    Int.natCast_one,left,right]
  grind

theorem Pays.pad (p : Pays u b f x) (eq : b+c = (h : Int))
    (ok : ∀ q, q < k → run k q v = q ∧ cost k q v = c) :
    Pays (u++v) h f x := by
  intro i
  have y := ok _ (f i).isLt
  rw [sum,join,(p i).1,y.1,y.2,Int.natCast_add,(p i).2]
  exact ⟨rfl,by omega⟩

theorem accommodates (hk : 3 ≤ k) (ok : legal o) : ∃ a d, Covers o a d := by
  obtain ⟨u,v,b,order,lo,hi⟩ := sufficient hk ok
  refine ⟨(blocks k u.length b).toNat,(turns k u.length b).toNat,?_⟩
  intro i j s t
  obtain ⟨m,c,⟨w,rfl,p⟩,len,eq⟩ := pad hk s t
  exact ⟨_,_,order.seq (Below.same w),by rw [List.length_append,len],lo.pad eq p,hi.pad eq p⟩

theorem finite (hk : 3 ≤ k) (ops : List (Request k)) (ok : ∀ o ∈ ops, legal o) :
    ∃ a d, ∀ o ∈ ops, Covers o a d := by
  induction ops
  · exact ⟨0,0,by simp⟩
  rename_i o ops ih
  obtain ⟨a,b,head⟩ := accommodates hk (ok o (by simp))
  obtain ⟨c,d,tail⟩ := ih (fun x m => ok _ (.tail _ m))
  refine ⟨max a c,max b d,?_⟩
  intro x hx i j s t
  rcases List.mem_cons.mp hx with rfl | old
  · exact head i j (by omega) (by omega)
  exact tail _ old i j (by omega) (by omega)

theorem uniform (hk : 3 ≤ k) (ops : List (Request k)) :
    (∃ n h, ∀ o ∈ ops, Code o n h) ↔ ∀ o ∈ ops, legal o := by
  constructor
  · rintro ⟨n,h,all⟩ o m
    obtain ⟨u,v,ord,_,p,q⟩ := all o m
    exact necessary hk ⟨_,_,_,ord,p,q⟩
  intro ok
  obtain ⟨a,d,full⟩ := finite hk ops ok
  exact ⟨_,_,fun o m => full o m a d (Nat.le_refl _) (Nat.le_refl _)⟩

end Pinwheel.Collective.Retry
