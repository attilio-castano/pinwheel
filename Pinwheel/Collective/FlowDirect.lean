import Pinwheel.Collective.FlowLogic

/-! The program, claims and outputs at a fixed width. No control bit enters
the compiled schedule. Only the certificate knows which pulse will occur. -/
namespace Pinwheel.Collective.Flow.Logic

open Duplex Chorus

variable {α : Type}

inductive Port (α : Type) where
  | bit (i : α)
  | pilot (side : Bool)
  deriving DecidableEq

structure Rule (α : Type) where
  short : Bool
  table : α → Table
  source : α → Offer

def box (x : α → Bool) : Pool (Port α)
  | .bit i => bitState (x i)
  | .pilot _ => .ready

def sound (double : Bool) (r : Rule α) :=
  (double || r.short) = true ∧ ∀ i, legal r.short (r.table i) = true

def say (double : Bool) (v : α → Offer) (u : Beat) : Port α → Offer
  | .bit i => speak (v i) u
  | .pilot b => fixed double b u

def order (double : Bool) (r : Rule α) (u : Beat) : Action (Port α) :=
  ⟨say double r.source u,fun
    | .bit i => listen r.short (r.table i) u
    | .pilot _ => empty, u.keep⟩

def action (double : Bool) (r : Rule α) := (score r.short).map (order double r)

def contributors (r : Rule α) (x : α → Bool) := fun i => paid (x i) (r.source i)

def role (double : Bool) (r : Rule α) (x : α → Bool) (c : Bool) (u : Beat) : Cue (Port α) :=
  ⟨order double r u,word c u,say double (contributors r x) u⟩

def predict (double : Bool) (r : Rule α) (x : α → Bool) (c : Bool) :=
  (score r.short).map (role double r x c)

def change (r : Rule α) (x : α → Bool) (c : Bool) :=
  fun i => eval (r.table i) (x i) c

variable {double c : Bool} {r : Rule α} {x : α → Bool}

theorem schedule :
    (predict double r x c).map Cue.action = action double r := by
  rw [predict,List.map_map]
  rfl

theorem clock : (action double r).length = if r.short then 8 else 14 := by
  simp only [action,List.length_map]
  cases r.short <;> rfl

theorem aligned : Checked (action double r) := by
  refine .inr ⟨[],order double r ⟨1,empty,early⟩,(action double r).tail,?_,?_,?_,?_⟩
  · rw [action,score]; rfl
  · simp [Valid]
  · exact .inl rfl
  intro i
  cases i <;> simp [order,say,fixed,empty,speak]

theorem bit_run (i : α) :
    localRun (encode (box x)) (predict double r x c) (.bit i) =
      trace r.short (r.table i) (r.source i) (x i) c := by
  rw [localRun,predict,List.map_map]
  have e : encode (box x) (.bit i) = initialBit (x i) := by
    simp [box,encode,bitState,initialBit]; cases x i <;> rfl
  rw [e]
  rfl

theorem pilot_run (b : Bool) :
    localRun (encode (box x)) (predict double r x c) (.pilot b) =
      check .live ((score r.short).map (leader double b c)) := by
  rw [localRun,predict,List.map_map]
  rfl

theorem prediction (h : sound double r) :
    (∀ i, (localRun (encode (box x)) (predict double r x c) i).valid = true) ∧
    (receipt (encode (box x)) (predict double r x c)).finish = box (change r x c) := by
  constructor
  · intro i; cases i with
    | bit j => rw [bit_run]; exact (data_ok _ _ _ _ _ (h.2 j)).1
    | pilot j => rw [pilot_run]; exact (leader_ok _ _ _ _ h.1).1
  funext i
  cases i with
  | bit j => simp only [receipt,bit_run]; exact (data_ok _ _ _ _ _ (h.2 j)).2.1
  | pilot j => simp only [receipt,pilot_run,(leader_ok double r.short j c h.1).2.1]; rfl

theorem debits (h : sound double r) (i : α) (b : Bool) :
    let m := receipt (encode (box x)) (predict double r x c)
    m.offers (.bit i) = (contributors r x i != .silent).toNat ∧
    m.offers (.pilot b) = cost double r.short b ∧ m.holds (.pilot b) = 0 := by
  simp only [receipt,bit_run,pilot_run]
  exact ⟨(data_ok _ _ _ _ _ (h.2 i)).2.2,(leader_ok _ _ _ _ h.1).2.2⟩

end Pinwheel.Collective.Flow.Logic
