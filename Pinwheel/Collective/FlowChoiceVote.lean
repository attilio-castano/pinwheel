import Pinwheel.Collective.FlowChoiceCount

/-! Two programs may share every remaining vote once at least one register
is empty. Holds on the losing side are renewed throughout the overlay. -/
namespace Pinwheel.Collective.Flow.Choice

open Screen
variable {α β γ : Type} {a : Bool} {x x' : Mask α} {y y' : Mask β}
  {P : Rule α} {Q : Rule β} {m n : Nat} {extra : Bool}
  {u : Vote α} {v : Vote β} {w : List (Vote α)} {l : List (Vote β)}

def answer (P : Rule α) (x : Mask α) (u : Vote α) :=
  P.jobs.any (fun i => x i && u.speakers i)

def keep (x : Mask α) (u : Vote α) (b : Bool) : Mask α :=
  fun i => x i && !(b && u.listeners i)

def cut (P : Rule α) (x : Mask α) (u : Vote α) := keep x u (answer P x u)

def run (P : Rule α) (x : Mask α) (w : List (Vote α)) := w.foldl (cut P) x

def Implements (P : Rule α) (w : List (Vote α)) := ∀ x, run P x w = P.select x

def idle : Vote α := ⟨nobody,nobody⟩

def merge (u : Vote α) (v : Vote β) : Vote (α ⊕ β) :=
  ⟨Sum.elim u.speakers v.speakers,Sum.elim u.listeners v.listeners⟩

def overlay : List (Vote α) → List (Vote β) → List (Vote (α ⊕ β))
  | [], l => l.map (merge idle)
  | w, [] => w.map (fun u => merge u idle)
  | u::w, v::l => merge u v :: overlay w l

theorem cons : run P x (u::w) = run P (cut P x u) w := by
  rfl

theorem seq {w' : List (Vote α)} : run P x (w++w') = run P (run P x w) w' := by
  exact List.foldl_append

theorem voted_bit : any P.jobs (enroll x) u.speakers = answer P x u := by
  rw [Binary.ballot]
  unfold seen yes answer
  congr 1
  funext i
  simp [offer,nobody]

theorem voted :
    step P.jobs (issue false false u) (enroll x) = enroll (cut P x u) := by
  funext i
  rw [change,voted_bit]
  simp only [enroll,showAt,nobody,cut,keep]
  grind [effect,free,mark]

theorem moves :
    Moves P.jobs (enroll x) (batch false false w) (enroll (run P x w)) := by
  induction w generalizing x
  · exact Moves.nil
  rename_i u w ih
  have s : Moves P.jobs (enroll x) [issue false false u] (enroll (cut P x u)) :=
    ordered_move (valid_cons.mpr ⟨.inl rfl,by simp [Valid]⟩) (by rw [finish_cons,voted]; rfl)
  exact s.trans ih

theorem Implements.realize (h : Implements P w) :
    Moves P.jobs (enroll x) (batch false false w) (enroll (P.select x)) := by
  rw [←h x]
  exact moves

theorem duration : (overlay w l).length = max w.length l.length := by
  induction w generalizing l
  · simp [overlay]
  rename_i u w ih
  cases l <;> simp [overlay,ih]

theorem shared :
    answer (join a P Q) (Sum.elim x y) (merge u v) = (answer P x u || answer Q y v) := by
  exact group_any

theorem gate {b : Bool} :
    keep (Sum.elim x y) (merge u v) b = Sum.elim (keep x u b) (keep y v b) := by
  funext i
  cases i <;> rfl

theorem unopposed (h : x = nobody ∨ u = idle ∨ y = nobody ∨ v = idle) :
    cut (join a P Q) (Sum.elim x y) (merge u v) = Sum.elim (cut P x u) (cut Q y v) := by
  rw [cut,shared,gate,cut,cut]
  have e {ι : Type} (g : List ι) : g.any (fun _ => false) = false := by simp
  rcases h with rfl|rfl|rfl|rfl <;> congr 1 <;> funext i <;> simp [answer,keep,idle,nobody,e]

theorem cut_idle : cut P x idle = x := by
  funext i
  simp [cut,keep,idle,nobody]

theorem cut_none : cut P nobody u = nobody := by
  funext i
  simp [cut,keep,nobody]

theorem idle_right : overlay (β:=β) w [] = w.map (fun u => merge u idle) := by
  cases w <;> rfl

theorem parallel (h : x = nobody ∨ w = [] ∨ y = nobody ∨ l = []) :
    run (join a P Q) (Sum.elim x y) (overlay w l) =
    Sum.elim (run P x w) (run Q y l) := by
  induction w generalizing l x y
  · rw [overlay]
    induction l generalizing y
    · rfl
    rename_i v l ih
    rw [List.map_cons,cons,unopposed (.inr (.inl rfl)),cons]
    rw [cut_idle,ih (by simp)]
  rename_i u w ih
  cases l
  · rw [idle_right,List.map_cons,←idle_right,cons,unopposed (by simp),cut_idle,cons,ih (by simp)]
  rename_i v l
  simp only [List.cons_ne_nil,or_false,false_or] at h
  rw [overlay,cons,unopposed (by grind),cons,cons]
  apply ih
  rcases h with rfl|rfl <;> simp [cut_none]

end Pinwheel.Collective.Flow.Choice
