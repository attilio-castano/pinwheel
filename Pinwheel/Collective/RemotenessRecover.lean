import Pinwheel.Collective.RemotenessCode

/-! For m bits the first m+1 activity counts determine the orbit forever.
A chain and a cycle agree at one endpoint until precisely that sample. -/
namespace Pinwheel.Collective.Remoteness



variable {V : Type} {F : Bits V → Bits V} {a : Label} {v : V} {n m : Nat}

theorem Mode.total (h : Mode F v a) (anti : Reverses F) (enough : a.fits n) :
    Hits F v n = a.code n := by
  cases h
  · rename_i no
    have silent := (Mode.off no).trace anti
    induction n
    · rfl
    rename_i n ih; rw [Hits, ih trivial, silent]; rfl
  · rename_i yes keep; exact Hits.initial (fun i _ => (Mode.alternating yes keep).trace anti i)
  rename_i t c; exact c.total anti (Nat.le_of_lt enough)

theorem Mode.read (h : Mode F v a) (anti : Reverses F) (enough : a.fits n) :
    decode n (Hits F v n) = a := by
  rw [h.total anti enough, Label.read enough]

theorem decoding {f : Bits (Fin m) → Bits (Fin m)} (anti : Reverses f)
    (enough : m < n) (x) : Mode f x (decode n (Hits f x n)) := by
  obtain ⟨a,h⟩ := mode f x
  rwa [h.read anti (h.limit anti enough)]

theorem recover {f : Bits (Fin m) → Bits (Fin m)} (anti : Reverses f)
    (enough : m < n) (x t) : run f t x = (decode n (Hits f x n)).bit t := by
  exact (decoding anti enough x).trace anti t

def line (x : Bits (Fin m)) (i : Fin m) :=
  if i.val = 0 then true else !x ⟨i.val-1, by omega⟩

def loop (x : Bits V) : Bits V := fun i => !x i

theorem loop.reverses : Reverses (loop (V := V)) := by
  intro x y le i h
  simp [loop] at *
  cases old : x i
  · rfl
  exact (le i old).symm.trans h

theorem line.reverses : Reverses (line (m := m)) := by
  intro x y le i h
  by_cases z : i.val = 0
  · simp [line,z]
  simp [line,z] at h ⊢
  apply Classical.byContradiction; intro ne
  simp at ne
  exact Bool.noConfusion ((le _ ne).symm.trans h)

theorem line.changes {j} (lt : j < m) : Changes line (⟨j,lt⟩ : Fin m) j := by
  induction j
  · intro eq; change false = true at eq; contradiction
  rename_i j ih; intro eq
  have neq := ih (by omega)
  apply neq
  change line (run line j) (⟨j+1,lt⟩ : Fin m) = line (run line (j+2)) ⟨j+1,lt⟩ at eq
  simpa [line] using eq

theorem loop.alternates (v : V) : Mode loop v .alternating := by
  refine .alternating rfl ?_
  intro t c; apply c
  change run loop t v = !!(run loop t v); simp

theorem sharp (m : Nat) :
    let x := Fin.last m
    (∀ t, t ≤ m+1 → run line t x = run loop t x) ∧
    run line (m+2) x ≠ run loop (m+2) x := by
  let x := Fin.last m
  have c : Changes line x m := line.changes (Nat.lt_succ_self m)
  have same : ∀ t, t ≤ m+1 → run line t x = run loop t x := by
    intro t le; rw [c.alternates line.reverses le, (loop.alternates x).trace loop.reverses]; rfl
  refine ⟨same, ?_⟩
  intro eq; apply c
  have steady : run loop m x = run loop (m+2) x := by
    change run loop m x = !!(run loop m x); simp
  exact (same _ (by omega)).trans (steady.trans eq.symm)

end Pinwheel.Collective.Remoteness
