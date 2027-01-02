import Pinwheel.Collective.FlowEntry

/-! Fold a program without a reload. A person's number of jobs entered
plus their last availability is the one-based award position. -/
namespace Pinwheel.Collective.Flow.Crew

open Duplex Screen

variable {ι : Type} {g : List ι} {i : ι} {s : Pool ι} {x : Mask ι}
  {j : Job ι} {js vs us : List (Job ι)} {t : Nat}

def jobs (js : List (Job ι)) := js.flatMap round
def tape (x : Mask ι) (js : List (Job ι)) := seed x :: jobs js
def fits (js : List (Job ι)) := ∀ j ∈ js, good j
def roster (g : List ι) (x : Mask ι) (js : List (Job ι)) := js.foldl (after g) x

def ticket (g : List ι) (x : Mask ι) : List (Job ι) → ι → Nat
  | [], i => (x i).toNat
  | j::js, i => (x i).toNat + ticket g (after g x j) js i

theorem costs : (tape x js).length = (js.map slots).sum+1 := by
  simp [tape,jobs,List.length_flatMap,duration]

theorem safe : Valid (jobs js) := by
  intro u m
  obtain ⟨_,_,b⟩ := List.mem_flatMap.mp m
  exact legal_job _ b

theorem ordered_tape : Valid (tape x js) := by
  exact valid_cons.mpr ⟨.inl rfl,safe⟩

theorem entered (z : Covers g) : step g (seed x) (forget initial) = enroll x := by
  funext i
  have p : any g (forget initial) (fun _ => true) = true := any_iff.mpr ⟨i,z i,rfl,rfl⟩
  rw [seed,change,p]
  simp [enroll,showAt,nobody,forget,initial,hold,effect,free,mark]
  grind

theorem ended (z : Covers g) (h : fits js) :
    finish g (enroll x) (jobs js) = enroll (roster g x js) := by
  induction js generalizing x
  · rfl
  rename_i j js ih
  rw [jobs,List.flatMap_cons,←jobs,finish_append,transition z (h _ List.mem_cons_self)]
  exact ih fun _ q => h _ (List.mem_cons_of_mem _ q)

theorem visits (z : Covers g) (h : fits js) :
    Fee.invoice g (enroll x) (jobs js) (enroll (roster g x js)) i = ticket g x js i := by
  induction js generalizing x
  · rw [ticket,Fee.invoice]
    change 0 + (enabled (enroll x) i).toNat = _
    rw [enter,Nat.zero_add]
  rename_i j js ih
  have e := h j List.mem_cons_self
  have k := ih (x:=after g x j) (fun _ q => h _ (List.mem_cons_of_mem _ q))
  rw [ticket,←k,Fee.invoice,Fee.invoice,jobs,List.flatMap_cons,←jobs,
    Fee.join legal_job safe,transition z e,counted e,Nat.add_assoc]
  rfl

theorem receipts (z : Covers g) (h : fits js) :
    Fee.invoice g (forget initial) (tape x js) (run g (forget initial) (tape x js)).finish i =
      ticket g x js i := by
  rw [←visits (i:=i) (x:=x) z h]
  have m : finish g (forget initial) [seed x] = enroll x := entered z
  have a : Valid [seed x] := valid_cons.mpr ⟨.inl rfl,by simp [Valid]⟩
  rw [Fee.invoice,Fee.invoice,show tape x js = [seed x] ++ jobs js by rfl,
    Fee.join a safe,m,Fee.one,←finish,finish_append,m,ended z h]
  simp [seed,issue]

theorem out (a : x i = false) : roster g x js i = false ∧ ticket g x js i = 0 := by
  induction js generalizing x
  · exact ⟨a,by simp [ticket,a]⟩
  rename_i j js ih
  have e : after g x j i = false := by simp [after,remain,a]
  rw [ticket,a,show roster g x (j::js) = roster g (after g x j) js by rfl]
  simpa using ih e

theorem first : ticket g x js i = 0 ↔ x i = false := by
  constructor
  · cases js <;> cases a : x i <;> simp [ticket,a]
  exact fun e => (out e).2

theorem waiting : ticket g x js i = js.length+1 ↔ roster g x js i = true := by
  induction js generalizing x
  · simp [ticket,roster]
  rename_i j js ih
  cases a : x i
  · have m := out (g:=g) (js:=j::js) a
    simp [m]
  rw [show roster g x (j::js) = roster g (after g x j) js by rfl,ticket,a,←ih]
  simp
  omega

theorem awarded : ticket g x (us++j::vs) i = us.length+1 ↔
    take g (roster g x us) j.races i = true := by
  induction us generalizing x
  · rw [List.nil_append,List.length_nil,show roster g x [] = x by rfl,ticket]
    cases a : x i
    · have u := out (g:=g) (js:=vs) (i:=i) (x:=after g x j) (by simp [after,remain,a])
      simp [u,take,a]
    simp [first,after,remain,a]
  rename_i v us ih
  cases a : x i
  · have m := out (g:=g) (js:=v::(us++j::vs)) a
    simp [m.2,take,(out (g:=g) (js:=v::us) a).1]
  rw [List.cons_append,ticket,a,List.length_cons,show roster g x (v::us) =
    roster g (after g x v) us by rfl,←ih]
  simp
  omega

end Pinwheel.Collective.Flow.Crew
