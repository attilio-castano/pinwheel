import Pinwheel.Collective.RetryRates

/-! Ordered words with a signed price for each input and alternative.
A common, freely chosen offset accounts for the work of executing them. -/
namespace Pinwheel.Collective.Retry

open Feedback (Below)

abbrev Price (k : Nat) := Fin k → Int

def amount (x : Price k) := ((List.finRange k).map x).sum

def Permitted (f g : Map k) (x y : Price k) :=
  Function.Injective f → Function.Injective g → amount x ≤ amount y

def Pays (w : List Bool) (b : Int) (f : Map k) (x : Price k) :=
  ∀ i, run k i.val w = (f i).val ∧ (cost k i.val w : Int) = b + x i

def Offers (f g : Map k) (x y : Price k) :=
  ∃ u v b, Below u v ∧ Pays u b f x ∧ Pays v b g y

def free : Price k := fun _ => 0

variable {k : Nat} {f g l r : Map k} {x y z t : Price k}
variable {u v : List Bool} {a b : Int}

theorem Pays.seq (p : Pays u a f x) (q : Pays v b g y) :
    Pays (u++v) (a+b) (g ∘ f) (fun i => x i+y (f i)) := by
  intro i
  rw [sum,join,(p i).1,Int.natCast_add,(p i).2,(q (f i)).2]
  exact ⟨(q (f i)).1,by dsimp; omega⟩

theorem Offers.seq (p : Offers f g x y) (q : Offers l r z t) :
    Offers (l ∘ f) (r ∘ g) (fun i => x i + z (f i)) (fun i => y i + t (g i)) := by
  obtain ⟨u,v,a,o,e,d⟩ := p
  obtain ⟨s,w,b,h,m,n⟩ := q
  exact ⟨_,_,_,o.seq h,e.seq m,d.seq n⟩

theorem Offers.shift (p : Offers f g x y) (s : Int) :
    Offers f g (fun i => s + x i) (fun i => s + y i) := by
  obtain ⟨u,v,a,o,e,d⟩ := p
  refine ⟨u,v,a-s,o,fun i => ⟨(e i).1,?_⟩,fun i => ⟨(d i).1,?_⟩⟩
  · rw [(e i).2]
    dsimp
    omega
  rw [(d i).2]
  dsimp
  omega

theorem Offers.change (p : Offers f g x y) (left : ∀ i, x i = z i) (right : ∀ i, y i = t i) :
    Offers f g z t := by
  rwa [← funext left,← funext right]

theorem plain (hk : 3 ≤ k) (f g : Map k) : Offers f g free free := by
  obtain ⟨u,v,o,⟨_,e⟩,⟨_,d⟩⟩ := universal hk f g
  let b := (2*k-2)*(2*(2*(k-1)*k)+2*(k-1)*k)
  exact ⟨u,v,b,o,fun i => ⟨(e i).1,by rw [(e i).2]; simp [b,free]⟩,
    fun i => ⟨(d i).1,by rw [(d i).2]; simp [b,free]⟩⟩

theorem Pays.returns (p : Pays u a f x) (inj : Function.Injective f) : Returns k u := by
  constructor
  · intro q h
    rw [show run k q u = _ from (p ⟨q,h⟩).1]
    exact (f _).isLt
  intro i j le lt eq
  rw [show run k i u = _ from (p ⟨i,le⟩).1,show run k j u = _ from (p ⟨j,lt⟩).1] at eq
  exact congrArg Fin.val (inj (Fin.ext eq))

private theorem fin_values (k : Nat) :
    (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem (by simp)
  intro i h h'
  simp

private theorem add_prices (x y : Price k) (xs : List (Fin k)) :
    (xs.map fun i => x i+y i).sum = (xs.map x).sum + (xs.map y).sum := by
  induction xs <;> simp_all only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] <;> omega

theorem amount_add (x y : Price k) :
    amount (fun i => x i+y i) = amount x+amount y := by
  exact add_prices x y _

theorem amount_sub (x y : Price k) :
    amount (fun i => x i-y i) = amount x-amount y := by
  have eq := amount_add (fun i => x i-y i) y
  simp only [Int.sub_add_cancel] at eq
  change amount x = _ at eq
  omega

theorem amount_fixed (k : Nat) (a : Int) :
    amount (k := k) (fun _ => a) = k*a := by
  simp [amount,List.map_const',List.sum_replicate_int]

theorem from_nat (xs : List (Fin k)) (f : Fin k → Nat) :
    ((xs.map f).sum : Int) = (xs.map fun i => (f i : Int)).sum := by
  induction xs <;> simp_all

theorem Pays.totals (p : Pays u a f x) :
    (total k u : Int) = k*a + amount x := by
  rw [total,← fin_values k,List.map_map,from_nat]
  simp only [Function.comp_def,fun i => (p i).2]
  rw [← amount,amount_add,amount_fixed]

theorem necessary (hk : 3 ≤ k) (p : Offers f g x y) : Permitted f g x y := by
  intro l r
  obtain ⟨u,v,b,o,e,d⟩ := p
  have := order hk o (e.returns l) (d.returns r)
  have := e.totals
  have := d.totals
  omega

end Pinwheel.Collective.Retry
