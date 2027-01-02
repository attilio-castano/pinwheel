import Pinwheel.Collective.FlowPaintPhase

/-! Which distinctions can a closed population keep? The exact
answer depends on whether anyone at that boundary can speak. -/
namespace Pinwheel.Collective.Flow.Capture

open Duplex

variable {ι : Type} {g : List ι} {p q z : States ι} {d : ι → Bool} {a : Bool}
  {i j : ι} {v w : List (Action ι)} {u : Action ι}

def compacted (b : Bool) : Phase → Phase
  | .a4 => if b then .a4 else .a5
  | x => reduce x

def saved (g : List ι) (p : States ι) : States ι := compacted (audible g p) ∘ p

def store (ι : Type) : Action ι := ink true Screen.nobody

def test (ι : Type) : Action ι := { ink false Screen.nobody with keep := empty }

def Agree (g : List ι) (p q : States ι) :=
  forget p = forget q ∧ (audible g p = true → synced p q)

def Equivalent (g : List ι) (p q : States ι) :=
  ∀ w, report (play g p w) = report (play g q w)

theorem heard_iff : audible g p = true ↔ ∃ i ∈ g, forget p i = .ready := by
  simp only [audible,List.any_eq_true]
  have k (s : Phase) : (!off s) = true ↔ hold s = .ready := by cases s <;> decide +kernel
  simp only [k,forget]

theorem silent (h : audible g p = false) : vote g u p = empty := by
  have z (i : ι) (m : i ∈ g) : off (p i) = true := by
    simpa using List.any_eq_false.mp h _ m
  simp [vote,empty,offers,state]
  grind

theorem Agree.all (h : Agree g p q) : Equivalent g p q := by
  intro l
  by_cases t : audible g p = true
  · exact report_synced (h.2 t)
  cases l
  · simp [play,report,h.1]
  rename_i r w
  have e : synced (next g r p) (next g r q) := by
    intro j
    rw [next,next,←same_vote h.1,silent (Bool.eq_false_iff.mpr t)]
    have b := congrFun h.1 j
    cases c : p j <;> cases d : q j <;> grind [forget,reduce,hold,update,empty]
  rw [report_cons,report_cons (p:=q),same_vote h.1,h.1,e.drop,report_synced e]

theorem Equivalent.agree (h : Equivalent g p q) : Agree g p q := by
  have t : forget p = forget q := congrArg Report.finish (h [])
  refine ⟨t,?_⟩
  intro a i
  have b := congrFun (congrArg Report.finish (h [test ι])) i
  have e : vote g (test ι) p = ⟨false,true⟩ := by
    change vote g (ink false Screen.nobody) p = _
    rw [ink_vote,a]; rfl
  have m := congrFun t i
  simp only [report,play,forget,next,←same_vote t,e] at b
  cases c : p i <;> cases d : q i <;> grind [forget,reduce,hold,test,ink,update,Screen.nobody,empty]

theorem sound (e : forget p = forget q) : audible g p = audible g q := by
  apply Bool.eq_iff_iff.mpr
  rw [heard_iff,heard_iff,e]

theorem coarse : forget (saved g p) = forget p := by
  funext j
  simp only [saved,Function.comp_apply,forget]
  cases p j <;> cases audible g p <;> rfl

theorem saved_eq : saved g p = saved g q ↔ Agree g p q := by
  constructor
  · intro e
    have h : forget p = forget q := by rw [←coarse (g:=g) (p:=p),e,coarse]
    refine ⟨h,?_⟩
    have t := sound (g:=g) h
    intro a i
    have z := congrFun e i
    simp only [saved,Function.comp_apply,←t,a] at z
    cases u : p i <;> cases v : q i <;> grind [saved,compacted,reduce]
  rintro ⟨h,a⟩
  funext i
  have u := congrFun h i
  have v := sound (g:=g) h
  have t : audible g p = true → reduce (p i) = reduce (q i) := fun e => a e i
  simp only [saved,Function.comp_apply,←v]
  cases r : p i <;> cases s : q i <;> grind [compacted,forget,hold,reduce]

theorem quotient : Equivalent g p q ↔ saved g p = saved g q := by
  rw [saved_eq]
  exact ⟨Equivalent.agree,Agree.all⟩

theorem kept : saved g (saved g p) = saved g p := by
  apply saved_eq.mpr
  refine ⟨coarse,?_⟩
  intro t i
  have e := (sound (g:=g) coarse).symm.trans t
  simp only [saved,Function.comp_apply,e]
  cases p i <;> rfl

theorem compact : synced (next g (store ι) p) (saved g p) := by
  intro k
  rw [next,store,ink_vote]
  simp only [saved,Function.comp_apply]
  cases p k <;> cases audible g p <;> rfl

theorem keep_active {n : Nat} : MovesAt g p (List.replicate (n+1) (store ι)) (saved g p) := by
  induction n
  · exact compact
  rename_i n ih
  rw [List.replicate_succ' ]
  have a : MovesAt g (saved g p) [store ι] (saved g p) := by
    have z := compact (g:=g) (p:=saved g p)
    rw [kept] at z
    exact z
  exact ih.trans a

theorem common {n : Nat} (h : audible g p = true) :
    MovesAt g p (List.replicate n (store ι)) p := by
  cases n
  · exact fun _ => rfl
  rename_i n
  intro i
  apply Eq.trans (keep_active (g:=g) (p:=p) (n:=n) i)
  simp only [saved,Function.comp_apply,h]
  cases p i <;> rfl

end Pinwheel.Collective.Flow.Capture
