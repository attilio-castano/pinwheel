import Pinwheel.Collective.CoincidenceReserve
import Pinwheel.Collective.RectangleUniversal

/-! Take all pairs across two static banks. The late contact gives multiplication. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot)
variable {n k m p : Nat} {x y z : Label} {l r : List Box}

structure Banks where
  first : List Box
  last : List Box

variable {b : Banks} {bs : List Banks}

def across (l r : List Box) := l.flatMap (fun a => r.map a.inter)

def pairs (b : Banks) := across b.first b.last

def size (b : Banks) := b.first.length + b.last.length

def pay (bs : List Banks) := (bs.map size).sum

def hit (b : Banks) (x y : Label) :=
  Rectangle.active b.first x y && Rectangle.active b.last x y

def parity : List Banks → Label → Label → Bool
  | [],_,_ => false
  | b::bs,x,y => hit b x y ^^ parity bs x y

def Solves (n : Nat) (bs : List Banks) :=
  ∀ x y : Label, x.length = n → y.length = n → parity bs x y = dot x y

theorem area : (across l r).length = l.length*r.length := by
  induction l
  · simp [across]
  rename_i a l ih
  unfold across at ih ⊢
  simp [ih,Nat.succ_mul,Nat.add_comm]

theorem bothYes : Rectangle.active (pairs b) x y = hit b x y := by
  apply Bool.eq_iff_iff.mpr
  simp only [Rectangle.active,pairs,across,List.any_eq_true,List.mem_flatMap,List.mem_map,
    hit,Box.inter,Box.holds,Bool.and_eq_true]
  constructor
  · rintro ⟨_,⟨a,t,r,u,rfl⟩,h,g⟩
    simp only [Bool.and_eq_true] at h g
    exact ⟨⟨a,t,h.1,g.1⟩,⟨r,u,h.2,g.2⟩⟩
  rintro ⟨⟨a,t,h,g⟩,⟨r,u,w,v⟩⟩
  exact ⟨_,⟨a,t,r,u,rfl⟩,by simp [h,g,w,v]⟩

theorem expand : Rectangle.read (bs.map pairs) x y = parity bs x y := by
  induction bs
  · rfl
  rename_i b bs ih
  rw [List.map_cons,Rectangle.read,bothYes,ih,parity]

theorem Solves.product (h : Solves n bs) : Rectangle.Correct n (bs.map pairs) := by
  intro x y a c
  rw [expand,h x y a c]

theorem one (h : Solves n [b]) : 2^n-1 ≤ b.first.length*b.last.length := by
  have v := Rectangle.oneGroup h.product
  rwa [pairs,area] at v

end Pinwheel.Collective.Coincidence
