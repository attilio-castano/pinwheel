import Pinwheel.Collective.FlowMarkerLast

/-! On two direct sites even a timed program needs two renewal patterns
for a nonidentity permutation. No scheduling restriction or length limit. -/
namespace Pinwheel.Collective.Flow.Marker

open Duplex Screen Basis

variable {p q r : States Bool} {a : Action Bool} {i : Bool} {w : List (Action Bool)}
  {f c d : Pair} {s : Phase}
  {x : Mask Bool} {t : Mask Bool → Mask Bool}

def input (x : Mask Bool) := encode (enroll x)

def finalState (w : List (Action Bool)) (x : Mask Bool) := (play sites (input x) w).finish

def acts (w : List (Action Bool)) (t : Mask Bool → Mask Bool) :=
  ∀ x, forget (finalState w x) = enroll (t x)

theorem start : sharp (input x) := by
  intro i
  cases m : x i <;> simp [input,encode,enroll,showAt,nobody,m]

theorem final_step : finalState (w ++ [a]) x = next sites a (finalState w x) := by
  simp [finalState,concat,Duplex.chain,play]

theorem active (m : uniform (w ++ [a]) c) (e : acts (w ++ [a]) t) (v : Function.Surjective t) :
    c.left = true := by
  cases y : c.left
  · have h : a.keep = c := m _ (by simp)
    obtain ⟨b,b'⟩ := v nobody
    obtain ⟨i,i'⟩ := v id
    obtain ⟨j,j'⟩ := v not
    have eb := e b
    have ei := e i
    have ej := e j
    rw [final_step,b'] at eb
    rw [final_step,i'] at ei
    rw [final_step,j'] at ej
    have full : ∀ k, hold (next sites a (finalState w b) k) = .early := fun k => congrFun eb k
    have only {p : States Bool} {i : Bool} (k : forget p i = .ready) : p i = .live := by
      unfold forget at k
      cases e : p i <;> grind [hold]
    have z : oppositeSites .early (next sites a (finalState w i)) (next sites a (finalState w j)) :=
      ⟨congrFun ei false,only (congrFun ei true),congrFun ej true,only (congrFun ej false)⟩
    obtain ⟨d,g⟩ := last (by rw [h,y]) full z
    have u : uniform w empty := fun a' ha => (m _ (List.mem_append_left _ ha)).trans (h.symm.trans d)
    have no := (pulls_back (p:=input j) (q:=input i) start start u g).1
    cases o : j false <;> simp [input,encode,enroll,showAt,nobody,o,hold] at no
  rfl

theorem unchanged_if_falling (d : ∀ x i, x i = false → t x i = false)
    (v : Function.Surjective t) : t = id := by
  obtain ⟨y,p⟩ := v everybody
  have a : y = everybody := by
    funext i
    have k := d y i
    rw [p] at k
    cases b : y i <;> simp [everybody,b] at k ⊢
  subst y
  have l : t nobody = nobody := funext (fun i => d _ _ rfl)
  funext x
  obtain ⟨b,e⟩ := v x
  have q := d b true
  have r := d b false
  rw [e] at q r
  have m : b = x ∨ x = nobody ∨ b = everybody := by
    simp only [nobody,everybody,funext_iff,Bool.forall_bool]
    grind
  rcases m with h|h|h <;> simp_all

theorem same (m : uniform w c) (e : acts w t) (v : Function.Surjective t) : t = id := by
  rcases List.eq_nil_or_concat w with rfl | ⟨l,b,rfl⟩
  · funext x
    have h : enroll x = enroll (t x) := decode_encode.symm.trans (e x)
    have k := congrArg enabled h
    rwa [enter,enter,eq_comm] at k
  rw [List.concat_eq_append] at e m
  have y := active m e v
  have s : sealedA (l ++ [b]) := fun _ h => by rw [m _ h,y]
  have allowed : Valid (l ++ [b]) := fun u h => .inl (s u h)
  apply unchanged_if_falling _ v
  intro x i h
  have o := permanent (s:=enroll x) (j:=i) s sites (by simp [enroll,showAt,h])
  have r := congrArg Report.finish (ordered_macro (s:=enroll x) (g:=sites) allowed _ decode_encode)
  have k : finish sites (enroll x) (l ++ [b]) = enroll (t x) := r.symm.trans (e x)
  rw [k] at o
  simpa [enroll,showAt,nobody] using o

theorem needed (e : ∀ x, Moves sites (enroll x) w (enroll (t x)))
    (v : Function.Surjective t) (h : t ≠ id) : ∃ a ∈ w, ∃ b ∈ w, a.keep ≠ b.keep := by
  have p : acts w t := by
    intro x
    obtain ⟨m,k,s⟩ := e x
    exact (congrArg Report.finish (k (input x) decode_encode)).trans s
  apply Classical.byContradiction
  intro z
  apply h
  cases w
  · exact same (c:=empty) (by simp [uniform]) p v
  rename_i a w
  exact same (c:=a.keep) (fun u m => Classical.byContradiction fun n =>
    z ⟨u,m,a,List.mem_cons_self,n⟩) p v

theorem enough :
    ∃ (t : Mask Bool → Mask Bool) (w : List (Action Bool)), Function.Surjective t ∧ t ≠ id ∧
      (∀ a ∈ w, a.keep = flush ∨ a.keep = wipe) ∧ ∀ x, Moves sites (enroll x) w (enroll (t x)) := by
  classical
  let d : Mask Bool := solo false
  have u : Role.filled d := ⟨fun k => Bool.false_ne_true (congrFun k false).symm,
    fun k => Bool.false_ne_true (congrFun k true)⟩
  refine ⟨InPlace.swap nobody d,Duo.tape false (Duo.proper.map (Duo.rename d)),
    fun x => ⟨_,InPlace.inverse _ _ x⟩,?_,?_,?_⟩
  · intro e
    have t := congrFun e nobody
    simp [InPlace.swap,u.1] at t
  · intro a k
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp k
    exact Duo.choices
  intro x
  exact ordered_move Duo.valid (Duo.two covered u (Duo.proper_check false))

end Pinwheel.Collective.Flow.Marker
