import Pinwheel.Collective.StarsEqualize

/-! The quotient and remainder determine a balanced collection of rows,
including the case of a zero letter budget. -/
namespace Pinwheel.Collective.Stars

variable {u v m n a b d : Nat} {i j k : Int} {w xs ys : List Nat} {s t : Nat}

def evenRows (n s : Nat) :=
  List.replicate (n-s%n) (s/n) ++ List.replicate (s%n) (s/n+1)

theorem sum_low (h : ∀ u ∈ w, v ≤ u) : w.length*v ≤ w.sum := by
  induction w
  · simp
  rename_i a t ih
  rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
  exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

theorem sum_high (h : ∀ u ∈ w, u ≤ v) : w.sum ≤ w.length*v := by
  induction w
  · simp
  rename_i a t ih
  rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
  exact Nat.add_le_add (ih (fun _ m => h _ (List.mem_cons_of_mem _ m))) (h _ List.mem_cons_self)

theorem Even.value (e : Even w) (h : a ∈ w) :
    a = w.sum/w.length ∨ a = w.sum/w.length + 1 := by
  have p := List.perm_cons_erase h
  have n := p.length_eq
  have s := income p
  rw [List.length_cons] at n
  rw [List.sum_cons] at s
  have q := Nat.div_add_mod w.sum w.length
  have r := Nat.mod_lt w.sum (show 0 < w.length by omega)
  by_cases v : a < w.sum / w.length
  · have b : (w.erase a).sum ≤ (w.erase a).length * (w.sum/w.length) :=
      sum_high (fun u m => Nat.le_trans (e u (List.mem_of_mem_erase m) a h) v)
    have t := congrArg (· * (w.sum/w.length)) n
    rw [Nat.succ_mul] at t
    omega
  by_cases z : w.sum/w.length + 1 < a
  · have c : w.length*(w.sum/w.length+1) ≤ w.sum := by
      apply sum_low
      intro u m
      have := e a h u m
      omega
    rw [Nat.mul_succ] at c
    omega
  omega

theorem determined (p : w.Perm (List.replicate m (w.sum/w.length) ++
    List.replicate n (w.sum/w.length + 1))) : w.Perm (evenRows w.length w.sum) := by
  have u := p.length_eq
  simp only [List.length_append,List.length_replicate] at u
  have q := income p
  rw [List.sum_append,List.sum_replicate_nat,List.sum_replicate_nat,Nat.mul_succ] at q
  have t := congrArg (· * (w.sum/w.length)) u
  rw [Nat.add_mul] at t
  have v := Nat.div_add_mod w.sum w.length
  rw [evenRows,show w.length-w.sum%w.length = m by omega,show w.sum%w.length = n by omega]
  exact p

theorem Even.arrange (e : Even w) : w.Perm (evenRows w.length w.sum) := by
  let f : Nat → Bool := fun u => u == w.sum/w.length
  let g : Nat → Bool := fun u => !f u
  have a : w.Perm (w.filter f ++ w.filter g) := (List.filter_append_perm f w).symm
  have y : w.filter f = List.replicate (w.filter f).length (w.sum/w.length) := by
    apply List.eq_replicate_of_mem
    intro b m
    exact beq_iff_eq.mp (List.mem_filter.mp m).2
  have x : w.filter g = List.replicate (w.filter g).length (w.sum/w.length + 1) := by
    apply List.eq_replicate_of_mem
    intro b m
    obtain ⟨p,z⟩ := List.mem_filter.mp m
    apply Or.resolve_left (e.value p)
    simpa [g,f] using z
  rw [y,x] at a
  exact determined a

theorem canonical (w : List Nat) : NoLarger w (evenRows w.length w.sum) := by
  obtain ⟨xs,h,f⟩ := balance w
  rw [h.1,h.2.1]
  exact (h.trans (better_perm f.arrange)).2.2

end Pinwheel.Collective.Stars
