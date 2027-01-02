import Pinwheel.Collective.FlowDateTruth

/-! Test any output date. Publish that date or the last date without contaminating other tests. -/
namespace Pinwheel.Collective.Flow.Date

variable {X : Type} {m n k j : Nat} {v l r : List (X → Nat)}
  {x y z : X} {u w f g : X → Nat} {a b : X → Prop}
  {ok : List (X → Nat) → Prop}

def atoms (v : List (X → Nat)) (k : Nat) :=
  v.flatMap (fun f => (List.range (k+1)).map fun j x => f x = j)

def detector (n k : Nat) (f : X → Nat) := gate (f :: fill ((List.range n).erase k))

def mask (n : Nat) (f : X → Nat) (j : Nat) (x : X) := if f x = j then n else j

theorem natural (e : SameAnswers (atoms v k) x y) : Agree v x y k := by
  intro f g j t
  apply e (fun x => f x = j)
  exact List.mem_flatMap.mpr ⟨f,g,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩⟩

theorem showBit (e : a ∈ atoms v k) (h : k ≤ m) : Shows m v k a := by
  obtain ⟨f,w,a⟩ := List.mem_flatMap.mp e
  obtain ⟨j,t,rfl⟩ := List.mem_map.mp a
  have b : Shows m v j (fun x => f x = j) := ⟨f,.source w,fun _ => Iff.rfl⟩
  exact b.later (by have y := List.mem_range.mp t; omega) h

theorem testOutput (e : Causal v f) (h : k+2 ≤ m) :
    Shows m v k (fun x => f x = k) := by
  apply boolean (s:=atoms v k) (fun _ t => showBit t (by omega)) _ h
  intro x y r
  exact e.preserve (natural r) _ (Nat.le_refl _)

theorem detectorValue (u : k < n) :
    detector n k f x = if f x = k then n else k := by
  unfold detector gate
  rw [show answers (f::fill ((List.range n).erase k)) x = f x :: (List.range n).erase k
      from congrArg (f x :: ·) filled]
  split
  · rename_i e
    rw [code]
    simp only [List.mem_cons,List.nodup_range.mem_erase_iff,List.mem_range]
    grind
  rw [code]
  simp only [List.mem_cons,List.nodup_range.mem_erase_iff,List.mem_range]
  grind

theorem retained (b : k < n) (e : Term (n+1) v f) :
    Term (n+1) v (detector n k f) := by
  unfold detector
  apply Built.apply
  · simp [width,fill,List.length_erase_of_mem (List.mem_range.mpr b)]
  intro g y
  rcases List.mem_cons.mp y with rfl|t
  · exact e
  obtain ⟨i,u,rfl⟩ := List.mem_map.mp t
  have x := List.mem_range.mp (List.mem_of_mem_erase u)
  exact constant (by omega)

theorem hide (e : Causal v f) (b : k < n) : Term (n+1) v (mask n f k) := by
  obtain ⟨g,t,y⟩ := testOutput (k:=k) (m:=n+1) e (by omega)
  have h : mask n f k = detector n k g := by
    funext x
    simp [mask,detectorValue b,y]
  exact h.symm ▸ retained b t

theorem combine (lim : ∀ x, f x ≤ n) :
    gate ((List.range n).map (mask n f)) = f := by
  funext x
  apply code.mpr
  constructor
  · intro h
    obtain ⟨g,c,b⟩ := answer.mp h
    obtain ⟨i,a,rfl⟩ := List.mem_map.mp c
    have v := List.mem_range.mp a
    unfold mask at b
    split at b <;> omega
  intro j t
  have h : j < n := Nat.lt_of_lt_of_le t (lim x)
  exact answer.mpr ⟨mask n f j,List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩,
    if_neg (Nat.ne_of_lt t).symm⟩

theorem complete (lim : ∀ x, f x ≤ n) : Term (n+1) v f ↔ Causal v f := by
  refine ⟨Built.causal,?_⟩
  intro b
  rw [←combine lim]
  apply Built.apply (by simp [width])
  intro g t
  obtain ⟨j,a,rfl⟩ := List.mem_map.mp t
  exact hide b (List.mem_range.mp a)

end Pinwheel.Collective.Flow.Date
