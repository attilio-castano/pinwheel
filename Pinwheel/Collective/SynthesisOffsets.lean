import Pinwheel.Collective.SynthesisCapacity

/-! One program for all inputs, with a single public translation to set the starting phase. -/
namespace Pinwheel.Collective.Synthesis

variable {f c w : Map} {k r m i j z : Int} {n t : Nat}

/-- Read the target at x+s, then adjust the result by e.
Both offsets are independent of x. -/
def offset (f : Map) (s e x : Int) := f (x+s)+e

variable {d s e : Int}

theorem Lift.offsets (l : Lift k f) (s e) : Lift k (offset f s e) := by
  constructor
  · intro i j le; unfold offset; have := l.order (i+s) (j+s) (by omega); omega
  intro j
  unfold offset
  rw [show j+k+s = j+s+k by omega,l.turn]
  omega

theorem Distance.offsets (a : Distance f d) (s e) : Distance (offset f s e) (d+s+e) := by
  constructor
  · intro j; unfold offset; have := a.upper (j+s); omega
  obtain ⟨j,h⟩ := a.hit
  refine ⟨j-s,?_⟩
  unfold offset
  rw [Int.sub_add_cancel,h]
  omega

theorem Realizes.bound (program : Realizes k w f n) (j) : j ≤ f j ∧ f j ≤ j+n := by
  obtain ⟨ds,rfl,ok,rfl⟩ := program
  induction ds generalizing j
  · simp [run]
  rename_i g ds ih
  have := (ok g (by simp)).move j
  have := ih (g j) (fun d h => ok d (List.mem_cons_of_mem _ h))
  rw [List.length_cons]
  change j ≤ run ds (g j) ∧ run ds (g j) ≤ _
  omega

theorem Realizes.thenDo {g : Map} (first : Realizes k w f n) (last : Realizes k w g t) :
    Realizes k w (fun x => g (f x)) (n+t) := by
  obtain ⟨ds,rfl,v,rfl⟩ := first
  obtain ⟨es,rfl,u,rfl⟩ := last
  refine ⟨ds++es,List.length_append,?_,funext (append ds es)⟩
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact v d h
  exact u d h

theorem Realizes.shift (k w) (n : Nat) : Realizes k w (fun x => x+n) n := by
  induction n
  · exact ⟨[],rfl,by simp,by funext; simp [run]⟩
  rename_i n ih
  have step : Realizes k w (fun x => x+1) 1 := by
    refine ⟨[fun x => x+1],rfl,?_,rfl⟩
    intro d hd
    rw [List.mem_singleton] at hd
    subst d
    exact ⟨fun j => by omega,fun _ _ => rfl,fun _ => by omega⟩
  rw [show (fun x : Int => x+↑(n+1)) = fun x : Int => x+n+1 by funext; omega]
  exact ih.thenDo step

theorem Realizes.unwind (a : Distance f n) (program : Realizes k w (offset f s 0) t)
    (le : t ≤ n) : Realizes k w f (↑(-s).toNat + t) := by
  obtain ⟨j,h⟩ := (a.offsets s 0).hit
  have := program.bound j
  have nonpos : s ≤ 0 := by omega
  have eq : (fun x : Int => offset f s 0 (x+↑(-s).toNat)) = f := by
    funext i; unfold offset
    rw [show i+↑(-s).toNat+s = i by omega,Int.add_zero]
  have res := (Realizes.shift k w (-s).toNat).thenDo program
  rwa [eq] at res

theorem withStart (p : Waits k m w) (l : Lift k f) (dist : Distance f d) (room : Enough k w n) :
    Realizes k w (offset f (n-d) 0) n := by
  apply (universal p).mpr room _ (l.offsets _ _)
  have := dist.offsets (n-d) 0
  rwa [show d+(↑n-d)+0 = ↑n by omega] at this

theorem needStart (p : Waits k m w)
    (all : ∀ f, Lift k f → ∃ s t, t ≤ n ∧ Realizes k w (offset f s 0) t) : Enough k w n := by
  intro i q lo hi
  apply Int.lt_of_not_ge
  intro poor
  have l := ramp.lift p.positive (i-(k-1-q)) n (k-1-q)
  obtain ⟨s,t,le,program⟩ := all _ l
  have dist := ramp.distance p.positive (i-(k-1-q)) n (by omega : 0 ≤ k-1-q)
  exact ramp.obstruction p lo hi poor (program.unwind dist le)

theorem universalStart (p : Waits k m w) :
    (∀ f, Lift k f → ∃ s, Realizes k w (offset f s 0) n) ↔ Enough k w n := by
  constructor
  · intro all
    apply needStart p
    intro g l
    obtain ⟨b,ok⟩ := all _ l
    exact ⟨b,n,Nat.le_refl _,ok⟩
  intro room g l
  obtain ⟨d,dist⟩ := l.turn.distance p.positive
  exact ⟨_,withStart p l dist room⟩

end Pinwheel.Collective.Synthesis
