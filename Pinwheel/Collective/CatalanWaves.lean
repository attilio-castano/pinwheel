import Pinwheel.Collective.CatalanCuts

/-! Wire programs over arbitrary lists of cuts. A true bit here is a denial. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {k d i j r s x y : Int} {a : Map}

abbrev Valid (k : Int) (rs : List Int) := ∀ r ∈ rs, 0 < r ∧ r < k

def initial : Matrix := fun d s => max 0 (s-d)

def Complete (k : Int) (rs : List Int) := Packed k (rs.foldl improve initial)

def wave : List Int → List Bool → Map
  | [], _ => id
  | _::_, [] => id
  | r::rs, v::vs => fun x => wave rs vs (gate r v x)

def Shifts (k : Int) (rs : List Int) :=
  ∀ d, 0 ≤ d → d < k → ∃ vs, vs.length = rs.length ∧
    ∀ i, d ≤ i → i < k → wave rs vs i = i-d

def write (a : Map) (H : Matrix) (f : Map) : List Int → List Bool
  | [] => []
  | r::rs => decide (veto a H r f) :: write (deal a r) (improve H r) f rs

variable {H : Matrix} {f : Map} {rs : List Int} {vs : List Bool}

theorem Valid.head (ok : Valid k (r::rs)) : 0 < r ∧ r < k := by
  exact ok r (by simp)

theorem Valid.tail (ok : Valid k (r::rs)) : Valid k rs := by
  exact fun x h => ok x (List.mem_cons_of_mem _ h)

theorem Census.fold (c : Census k a H) (ok : Valid k rs) :
    Census k (rs.foldl deal a) (rs.foldl improve H) := by
  induction rs generalizing a H
  · exact c
  rename_i r rs ih
  exact ih (c.next ok.head.1 ok.head.2) ok.tail

theorem wave.sorted (rs vs) : Sorted (wave rs vs) := by
  induction rs generalizing vs
  · exact fun _ _ h => h
  rename_i r rs ih
  cases vs
  · exact fun _ _ h => h
  rename_i v vs
  exact fun x y h => ih vs _ _ (gate.sorted r v x y h)

theorem write.length (a H f rs) : (write a H f rs).length = rs.length := by
  induction rs generalizing a H <;> simp_all [write]

theorem write.combine (a H f g rs) : write a H (both f g) rs =
    List.zipWith (· || ·) (write a H f rs) (write a H g rs) := by
  induction rs generalizing a H
  · rfl
  rename_i r rs ih
  simp only [write,List.zipWith_cons_cons,ih,List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  unfold veto both
  dsimp only
  omega

theorem write.step (a H f r rs x) :
    wave (r::rs) (write a H f (r::rs)) x =
      wave rs (write (deal a r) (improve H r) f rs) (applyCut a H r f x) := by
  simp [wave,write,gate,applyCut]

theorem write.stable (ok : Valid k rs) (good : Rule k f) (lo : 0 ≤ i) (hi : i < k)
    (c : Census k a H) (matchAt : H (i-f i) s = f i) (start : 0 ≤ s) (stop : s < k) :
    let answer := wave rs (write a H f rs) s
    0 ≤ answer ∧ answer < k ∧ rs.foldl improve H (i-f i) answer = f i := by
  induction rs generalizing s a H
  · exact ⟨start,stop,matchAt⟩
  rename_i r rs ih
  obtain ⟨u,v⟩ := ok.head
  have bounds := gate.range (veto a H r f) u start stop
  dsimp only
  rw [step]
  exact ih ok.tail (c.next u v) (improve.stable c good u v lo hi matchAt) bounds.1 bounds.2

theorem Complete.correct (done : Complete k rs) (ok : Valid k rs)
    (good : Rule k f) (lo : 0 ≤ i) (hi : i < k) :
    wave rs (write id initial f rs) i = f i := by
  have := good.valid i lo hi
  obtain ⟨low,high,stable⟩ := write.stable ok good lo hi (Census.initial k)
    (s := i) (by omega) lo hi
  have packed := done (i-f i) _ (by omega) (by omega) low (by omega)
  unfold initial at *
  omega

def Universal (k : Int) (rs : List Int) :=
  ∀ f, Rule k f → ∃ vs, vs.length = rs.length ∧ ∀ i, 0 ≤ i → i < k → wave rs vs i = f i

theorem Universal.shifts (all : Universal k rs) : Shifts k rs := by
  intro d lo hi
  let f (i : Int) := max 0 (i-d)
  have rule : Rule k f := by
    constructor
    · intro i u v; unfold f; omega
    intro u v l m h; unfold f; omega
  obtain ⟨vs,len,eq⟩ := all f rule
  refine ⟨vs,len,?_⟩
  intro i u v
  rw [eq i (by omega) v]
  unfold f; omega

end Pinwheel.Collective.Catalan
