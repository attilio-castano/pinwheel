import Pinwheel.Collective.FlowChoiceCode

/-! The public A bits suffice even at a single job with only one private bit.
Compare to the public transcript of any deterministic method with the same inputs. -/
namespace Pinwheel.Collective.Flow.Choice

open Screen
variable {α β γ : Type} {a : Bool} {x x' : Mask α} {y y' : Mask β}
  {P : Rule α} {Q : Rule β} {m n : Nat} {extra : Bool}
  {u : Vote α} {v : Vote β} {w : List (Vote α)} {l : List (Vote β)}

def trace (P : Rule α) (x : Mask α) (w : List (Vote α)) :=
  (Flow.run P.jobs (enroll x) (batch false false w)).words.map Duplex.Pair.left

def message (P : Rule α) (w : List (Vote α)) (x : Mask α) : Admit.Message w.length :=
  fun j => (trace P x w)[j.val]?.getD false

theorem trace_size : (trace P x w).length = w.length := by
  simp [trace,Flow.size,batch]

theorem read {i : α} (h : x i = x' i) (e : trace P x w = trace P x' w) :
    run P x w i = run P x' w i := by
  induction w generalizing x x'
  · exact h
  rename_i u w ih
  simp only [trace,batch,List.map_cons,Flow.run,early_vote,voted,voted_bit,List.cons.injEq] at e
  rw [cons,cons]
  apply ih _ e.2
  simp [cut,keep,h,e.1]

theorem unpack (h : message P w x = message P w x') : trace P x w = trace P x' w := by
  apply List.ext_getElem (by simp [trace_size])
  intro j b d
  have z := congrFun h ⟨j,by simpa [trace_size] using b⟩
  simpa [message,List.getElem?_eq_getElem b,List.getElem?_eq_getElem d] using z

theorem Implements.local_grants (h : Implements P w) :
    Informs P false (message P w) := by
  intro x y e
  refine ⟨?_,by simp⟩
  intro i z
  rw [←h x,←h y]
  exact read z (unpack e)

theorem Plan.tight {t : Nat} (r : Plan P m (2^t) t) :
    ∃ send : Mask α → Admit.Message t, Informs P false send := by
  have h : ∃ send : Mask α → Admit.Message r.votes.length, Informs P false send :=
    ⟨_,r.live.local_grants⟩
  rwa [r.time] at h

end Pinwheel.Collective.Flow.Choice
