import Pinwheel.Collective.RectangleSingle

/-! Cover all the positive entries. The OR construction pays exactly the minimum. -/
namespace Pinwheel.Collective.Rectangle

variable {n m : Nat} {u v w : Label → Int} {x y : Label} {s t : Int}
variable {r q : Box} {f g h : Board}
variable {f' g' : Board} {a b : Int}
variable {l : List Box} {ls : List (List Box)}
variable {z : Label} {pred : Label → Bool}

def one : Label → Int := fun _ => 1

def votes (l : List Box) : Board := fun x y => hits l x y

theorem imbalance : sum n (walsh n one) = size n := by
  induction n
  · rfl
  rename_i n ih
  rw [sum,up]
  have v (b : Bool) : half one b = one := rfl
  simp only [first,second,v,add,sub,ih]
  omega

theorem balance : mass n whole matrix = size n := by
  rw [weights]
  unfold whole bit twist
  simp only [if_true,Int.one_mul]
  exact imbalance

theorem nextVote : votes (r::l) = plus (restrict r ones) (votes l) := by
  funext x y
  cases h : r.holds x y <;> simp [votes,hits,plus,restrict,ones,h] <;> omega

theorem upper (h : ∀ r ∈ l, Pure n r) :
    2*mass n whole (votes l) ≤ l.length * size n := by
  induction l
  · have u : votes [] = times 0 ones := by
      funext x y
      simp [votes,hits,times]
    rw [u,massTimes]
    simp
  rename_i r l ih
  have v : whole.inter r = r := by simp [Box.inter,whole]
  rw [nextVote,massPlus,massInter,v,List.length_cons,Int.natCast_add,Int.add_mul]
  have g := maximum (h r List.mem_cons_self)
  have a := ih (fun q b => h q (List.mem_cons_of_mem _ b))
  simp only [Int.natCast_one,Int.one_mul]
  omega

theorem single (h : Correct n [l]) (a : x.length = n) (b : y.length = n) :
    active l x y = dot x y := by
  simpa [read] using h _ _ a b

theorem pure (h : Correct n [l]) (r : Box) (v : r ∈ l) : Pure n r := by
  intro x a t y b u
  rw [←single h a b]
  exact List.any_eq_true.mpr ⟨r,v,by simp [Box.holds,t,u]⟩

theorem lower (h : Correct n [l]) :
    size n*size n ≤ size n + 2*mass n whole (votes l) := by
  rw [←total,←balance (n:=n),←massTimes,←massPlus]
  apply massMono
  intro x y a b
  change 1 ≤ sign (dot x y) + 2 * hits l x y
  rw [←single h a b]
  have u := positiveVotes (l:=l) (x:=x) (y:=y)
  have v : 0 ≤ hits l x y := Int.natCast_nonneg _
  cases t : active l x y <;> simp [t,sign] at u ⊢ <;> omega

theorem oneGroup (h : Correct n [l]) : 2^n-1 ≤ l.length := by
  have a := upper (pure h)
  have b := lower h
  have u : size n ≤ 1+l.length := by
    apply Int.le_of_mul_le_mul_right _ (positive (n:=n))
    rw [Int.add_mul,Int.one_mul]
    omega
  have y : ((2^n : Nat) : Int) = size n := Int.natCast_pow _ _
  omega

theorem exactGroup : Correct n [group 0 n] ∧ (group 0 n).length = 2^n-1 ∧
    ∀ l, Correct n [l] → (group 0 n).length ≤ l.length := by
  refine ⟨?_,groupSize,fun l h => groupSize ▸ oneGroup h⟩
  have h := correct (ds:=[n])
  simpa [schedule] using h

end Pinwheel.Collective.Rectangle
