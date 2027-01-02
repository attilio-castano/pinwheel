import Pinwheel.Collective.HistogramKernel
import Pinwheel.Collective.QueryCount

/-! Any four-bin histogram with known total can be realized.
Count the answers and the available pairs of distinct ordered times. -/
namespace Pinwheel.Collective.Histogram

open Query Crossing

variable {A B : Type} {s : A → Prop} {r : B → Prop} {g m n u w d : Nat}

def pairs : Nat → Nat
  | 0 => 0
  | n+1 => pairs n + n

def triples : Nat → Nat
  | 0 => 0
  | n+1 => triples n + pairs n

def chain (n : Nat) (x : Nat × Nat) := x.1 < x.2 ∧ x.2 < n

def separators (n : Nat) (x : (Nat × Nat) × Nat) := chain x.2 x.1 ∧ x.2 < n

def parse (g : Nat) (x : (Nat × Nat) × Nat) : Four :=
  ⟨x.1.1,(x.1.2 : Int)-x.1.1-1,(x.2 : Int)-x.1.2-1,(g : Int)+2-x.2⟩

theorem push (c : Count s n) (f : A → B) (inj : Function.Injective f)
    (rule : ∀ y, r y ↔ ∃ x, s x ∧ f x = y) : Count r n := by
  obtain ⟨l,ok,rfl,all⟩ := c
  refine ⟨l.map f,image ok (fun _ _ _ _ eq => inj eq),by simp,?_⟩
  intro y
  simp [all,rule]

theorem stack (p : Nat → A → Prop)
    (base : Count (fun x : A × Nat => p x.2 x.1 ∧ x.2 < n) m)
    (layer : Count (p n) u) :
    Count (fun x : A × Nat => p x.2 x.1 ∧ x.2 < n+1) (m+u) := by
  have top : Count (fun x : A × Nat => p n x.1 ∧ x.2 = n) u := by
    apply push layer (fun a => (a,n)) (fun _ _ eq => congrArg Prod.fst eq)
    rintro ⟨a,k⟩
    simp only [Prod.mk.injEq]
    constructor
    · exact fun h => ⟨a,h.1,rfl,h.2.symm⟩
    rintro ⟨x,h,rfl,rfl⟩
    exact ⟨h,rfl⟩
  have sum := disjoint base top (fun x a b => by omega)
  have eq : (fun x : A × Nat => p x.2 x.1 ∧ x.2 < n+1) =
      (fun x => p x.2 x.1 ∧ x.2 < n ∨ p n x.1 ∧ x.2 = n) := by
    funext x
    by_cases h : x.2 = n
    · simp [h]
    simp [h,show x.2 < n+1 ↔ x.2 < n by omega]
  rwa [eq]

theorem chainCount (n : Nat) : Count (chain n) (pairs n) := by
  induction n
  · exact ⟨[],by simp,rfl,by simp [chain]⟩
  rename_i n ih
  exact stack (fun n k => k < n) ih
    ⟨List.range n,List.nodup_range,List.length_range,fun _ => List.mem_range⟩

theorem cutCount (n : Nat) : Count (separators n) (triples n) := by
  induction n
  · exact ⟨[],by simp,rfl,by simp [separators]⟩
  rename_i n ih
  exact stack chain ih (chainCount _)

theorem parseInjective (g : Nat) : Function.Injective (parse g) := by
  rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩ eq
  simp only [parse,Four.mk.injEq] at eq
  simp only [Prod.mk.injEq]
  omega

theorem histogramCount (g : Nat) : Count (fun v => valid v g) (triples (g+3)) := by
  apply push (cutCount (g+3)) _ (parseInjective g)
  rintro ⟨h,b,a,z⟩
  simp only [valid,total,separators,chain,parse,Four.mk.injEq]
  constructor
  · intro ok
    exact ⟨((h.toNat,(h+b+1).toNat),(h+b+a+2).toNat),by dsimp; omega⟩
  rintro ⟨⟨⟨i,j⟩,k⟩,p,eq⟩
  dsimp at p eq
  omega

theorem twice (u : Nat) : 2 * pairs (u+1) = u*(u+1) := by
  induction u
  · rfl
  rename_i u ih
  rw [pairs,Nat.mul_add,ih]
  grind

theorem six (g : Nat) : 6 * triples (g+3) = (g+1)*(g+2)*(g+3) := by
  induction g
  · rfl
  rename_i g ih
  rw [show g+1+3 = g+3+1 by omega,triples,Nat.mul_add,ih]
  have := twice (g+2)
  grind

def Recovers (s : A → Prop) (g : Nat) :=
  ∃ read : A → Four, ∀ v, valid v g → ∃ x, s x ∧ read x = v

theorem alphabet (count : Count s n) : Recovers s g ↔ triples (g+3) ≤ n := by
  classical
  obtain ⟨codes,unique,len,ok⟩ := count
  obtain ⟨answers,nd,size,all⟩ := histogramCount g
  constructor
  · rintro ⟨read,yes⟩
    have sub : answers ⊆ codes.map read := by
      intro v member
      obtain ⟨x,on,eq⟩ := yes v ((all _).mp member)
      exact List.mem_map.mpr ⟨x,(ok x).mpr on,eq⟩
    simpa [size,len] using nd.length_le_of_subset sub
  intro le
  let read := fun x => if h : codes.idxOf x < answers.length then answers[codes.idxOf x] else 0
  refine ⟨read,fun v hv => ?_⟩
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ((all v).mpr hv)
  have bound : i < codes.length := by omega
  refine ⟨codes[i],(ok _).mp (List.getElem_mem _),?_⟩
  have lt := List.idxOf_lt_length_iff.mpr (List.getElem_mem bound)
  have same : codes.idxOf codes[i] = i := (List.getElem_inj unique).mp (List.getElem_idxOf lt)
  simpa [read,same,hi] using eq

theorem plain (g m n : Nat) : Recovers (fun _ : Fin m × Fin n => True) g ↔
    (g+1)*(g+2)*(g+3) ≤ 6*(m*n) := by
  obtain ⟨l,nd,size,all⟩ := (Pairs.fins m).prod (Pairs.fins n)
  rw [alphabet (n := m*n) ⟨l,nd,size,by simp [all]⟩,← six]
  omega

end Pinwheel.Collective.Histogram
