import Pinwheel.Collective.FlowPair

/-! Both the overlapping layout, including empty turns, and the ordered
program when nobody ever listens on B have the forbidden-pair property. -/
namespace Pinwheel.Collective.Flow

open Duplex
open Revival (Live)

variable {ι κ : Type} {g : List ι} {i j : ι} {s : Live ι}
  {t u : Live ι → Live ι}
  {a : Action ι} {w : List (Action ι)} {b : Inhibit.Command ι}

def earlyOnly (w : List (Action ι)) := ∀ a ∈ w, ∀ j, (a.drop j).right = false

def bitPool (s : Live ι) : Pool ι := fun i => if s i then .ready else .early

def solo (g : List ι) (a : Action ι) :=
  single g ⟨fun i => a.offer i == .left,fun i => (a.drop i).left⟩ (fun _ => !a.keep.left)

def unary (g : List ι) (s : Live ι) : List (Action ι) → Live ι
  | [] => s
  | a::w => unary g (solo g a s) w

def old (g : List ι) (b : Inhibit.Command ι) :=
  single g ⟨fun i => b.data && b.enable && b.offer i,b.drop⟩ (fun s => !(b.data && g.any s))

theorem thin_unary (g : List ι) (w : List (Action ι)) : thin (fun x => unary g x w) := by
  induction w
  · exact .inl (fun _ => .inl rfl)
  rename_i a w ih
  exact thin_comp (thin_single _ _ _) ih

theorem says : (answers g a (bitPool s)).left = g.any (fun i => s i && a.offer i == .left) := by
  rw [answers]
  dsimp only
  congr 1
  funext i
  cases c : s i <;> simp [send,bitPool,free,c]

theorem early_step (h : ∀ j, (a.drop j).right = false) : step g a (bitPool s) = bitPool (solo g a s) := by
  funext i
  simp only [step,advance,says,h,solo,bitPool,single]
  cases q : g.any (fun i => s i && a.offer i == .left) <;> cases k : a.keep.left <;>
    cases d : (a.drop i).left <;> cases e : s i <;> simp [e,Revival.full,d]

theorem early_unary (h : earlyOnly w) : finish g (bitPool s) w = bitPool (unary g s w) := by
  induction w generalizing s
  · rfl
  rename_i a w ih
  rw [finish_cons,early_step (h _ List.mem_cons_self),unary]
  exact ih (fun b m => h _ (List.mem_cons_of_mem _ m))

theorem old_step : old g b s = Revival.act g b s := by
  have e : g.any (fun i => s i && (b.data && b.enable && b.offer i)) = Revival.reply g b s := by
    apply Bool.eq_iff_iff.mpr
    simp [Revival.reply]
    grind
  have z : Revival.reply g b s = true → (b.data && g.any s) = true := by
    simp [Revival.reply]
    grind
  simp only [old,single,e,Revival.act]
  grind

theorem thin_old (g : List ι) (w : List (Inhibit.Command ι)) : thin (fun x => Revival.run g x w) := by
  induction w
  · exact .inl (fun _ => .inl rfl)
  rename_i a w ih
  have e : old g a = Revival.act g a := funext fun _ => old_step
  rw [show (fun x => Revival.run g x (a :: w)) = (fun x => Revival.run g (old g a x) w) by
    simp only [Revival.run,e]]
  exact thin_comp (thin_single _ _ _) ih

end Pinwheel.Collective.Flow
