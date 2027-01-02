import Pinwheel.Collective.SynthesisVeto

/-! Remove every veto except those used at right boundaries. The resulting word has minimum veto count. -/
namespace Pinwheel.Collective.Synthesis

variable {f c w : Map} {k r m i j z : Int} {n t : Nat}

variable {xs : List Int} {x y d : Map} {ds : List Map}

def prune (k : Int) (xs : List Int) (x : Map) : List Map → List Map
  | [] => []
  | d::ds => edit k xs x d :: prune k xs (fun i => d (x i)) ds

def payment (k : Int) (ds : List Map) : Int := ((ds.map (bill k)).sum : Nat)

def delaySum (xs : List Int) (n : Nat) (x y : Map) :=
  (xs.map (fun i => (n : Int)+x i-y i)).sum

def price (k : Int) (f : Map) (n : Nat) := delaySum (edge k f) n id f

theorem delaySum.zero (xs x) : delaySum xs 0 x x = 0 := by
  induction xs <;> simp_all [delaySum]

theorem delaySum.step (valid : Date k w d) (xs x y n) :
    delaySum xs (n+1) x y = (held xs x d).length + delaySum xs n (fun i => d (x i)) y := by
  induction xs
  · simp [delaySum,held]
  rename_i i is ih
  have := valid.move (x i)
  simp only [delaySum,held,List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq] at *
  split
  · rw [List.length_cons]; omega
  omega

theorem prune.length (k xs x ds) : (prune k xs x ds).length = ds.length := by
  induction ds generalizing x <;> simp_all [prune]

theorem prune.valid (ok : ∀ d ∈ ds, Date k w d) (xs x) : ∀ d ∈ prune k xs x ds, Date k w d := by
  induction ds generalizing x
  · simp [prune]
  rename_i d ds ih
  intro e he
  rw [prune,List.mem_cons] at he
  rcases he with rfl | tail
  · exact edit.date (ok d (by simp)) _ _
  exact ih (fun d hd => ok d (List.mem_cons_of_mem _ hd)) _ e tail

theorem prune.keep (h : i ∈ xs) (k x ds) : run (prune k xs x ds) (x i) = run ds (x i) := by
  induction ds generalizing x
  · rfl
  rename_i d ds ih
  rw [prune]
  change run (prune k xs (fun j => d (x j)) ds) (edit k xs x d (x i)) = _
  rw [edit.keep h]
  exact ih _

theorem prune.more (ok : ∀ d ∈ ds, Date k w d) (xs x j) : run ds j ≤ run (prune k xs x ds) j := by
  induction ds generalizing j x
  · exact Int.le_refl _
  rename_i d ds ih
  have valid := fun g h => ok g (List.mem_cons_of_mem d (l := ds) h)
  rw [prune]
  change run ds (d j) ≤ run (prune k xs (fun i => d (x i)) ds) (edit k xs x d j)
  exact Int.le_trans (sorted valid _ _ (edit.more (ok d (by simp)) xs x j)) (ih valid _ _)

theorem run.lift (ok : ∀ d ∈ ds, Date k w d) : Lift k (run ds) := by
  exact ⟨sorted ok,period ok⟩

theorem prune.same (pos : 0 < k) (ok : ∀ d ∈ ds, Date k w d) :
    run (prune k (edge k (run ds)) id ds) = run ds := by
  apply edge.enough pos (run.lift ok) (run.lift (valid ok _ _)) (more ok _ _)
  intro i hi
  exact keep hi k id ds

theorem payment.cons (k d ds) : payment k (d::ds) = (bill k d : Int)+payment k ds := by
  simp [payment]

theorem payment.bound (pos : 0 < k) (ok : ∀ d ∈ ds, Date k w d) (nd : xs.Nodup)
    (sep : Separate k xs (fun i => run ds (x i))) :
    delaySum xs ds.length x (fun i => run ds (x i)) ≤ payment k ds := by
  induction ds generalizing x
  · change delaySum xs 0 x x ≤ 0; rw [delaySum.zero]; omega
  rename_i d ds ih
  have valid : ∀ g ∈ ds, Date k w g := fun g h => ok g (List.mem_cons_of_mem _ h)
  have letter := ok d (by simp)
  have now := bill.minimum pos letter nd (Separate.before (x := x) (run.period ok) sep)
  have tail := ih (x := fun i => d (x i)) valid sep
  rw [cons,List.length_cons, delaySum.step letter]
  change (↑(held xs x d).length : Int) + delaySum xs ds.length (fun i => d (x i))
    (fun i => run ds (d (x i))) ≤ ↑(bill k d) + payment k ds
  omega

theorem prune.bound (ok : ∀ d ∈ ds, Date k w d) (xs x) :
    payment k (prune k xs x ds) ≤ delaySum xs ds.length x (fun i => run ds (x i)) := by
  induction ds generalizing x
  · change 0 ≤ delaySum xs 0 x x; rw [delaySum.zero]; omega
  rename_i d ds ih
  have valid : ∀ g ∈ ds, Date k w g := fun g h => ok g (List.mem_cons_of_mem _ h)
  have letter := ok d (by simp)
  have now := edit.minimal letter xs x
  have tail := ih valid (fun i => d (x i))
  rw [prune,payment.cons,List.length_cons,delaySum.step letter]
  change ↑(bill k (edit k xs x d)) + payment k (prune k xs (fun i => d (x i)) ds) ≤
    ↑(held xs x d).length + delaySum xs ds.length (fun i => d (x i)) (fun i => run ds (d (x i)))
  omega

theorem lowerPrice (pos : 0 < k) (ok : ∀ d ∈ ds, Date k w d) :
    price k (run ds) ds.length ≤ payment k ds := by
  exact payment.bound (x := id) pos ok (edge.once _ _) (edge.separate (run.lift ok))

theorem prune.optimal (pos : 0 < k) (ok : ∀ d ∈ ds, Date k w d) :
    payment k (prune k (edge k (run ds)) id ds) = price k (run ds) ds.length := by
  apply Int.le_antisymm (bound ok _ _)
  have := lowerPrice pos (valid ok (edge k (run ds)) id)
  rwa [same pos ok,length] at this

theorem exactPrice (pos : 0 < k) (real : Realizes k w f n) :
    ∃ ds, ds.length = n ∧ (∀ d ∈ ds, Date k w d) ∧ run ds = f ∧ payment k ds = price k f n := by
  obtain ⟨ds,rfl,ok,rfl⟩ := real
  exact ⟨_,prune.length _ _ _ _,prune.valid ok _ _,prune.same pos ok,prune.optimal pos ok⟩

end Pinwheel.Collective.Synthesis
