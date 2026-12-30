import Pinwheel.Collective.DrainClock

/-! The last symbol of the last command is the end of the program.
Recover the final digit and two signed bills from the two BUSY
falls. Precompute the required budgets from the instruction list. -/
namespace Pinwheel.Collective.Feedback.Choice.Command

open Weight (charge charge_append)
open Drain (Lookup Fits Correct Config Clear Observed full digit time)
open Program.StreamingReady PairClock

variable {α : Type} {n b j : Nat}
variable (one : α) (others : List α) (ds : List (Command α n b j))

def input (i : α) := header ++ tx ds i

def data := Question.combine one others (input ds)

def cost (s : Bool) := 2 + (ds.length : Int) * money b j s + bill one others ds s 0

def recover (box : Lookup) (num b j cl er dc de : Nat) : Option (Digit × Int × Int) := do
  let (i,l,r) ← Drain.decode box full dc de
  if h : i.val < 5 ∧ l ≤ cl ∧ r ≤ er then
    some (⟨i.val,h.1⟩, (cl : Int)-l-2-(num : Int)*money b j false,
          (er : Int)-r-2-(num : Int)*money b j true)
  else none

@[simp] theorem input_length (i : α) : (input ds i).length = 4+n*ds.length := by
  simp [input,header]
  omega

theorem jointData : data one others ds = header ++ line one others ds := by
  change Question.combine one others (fun i => header ++ tx ds i) = header ++ line one others ds
  simpa [line,tx] using Question.frame (ds.map Command.test) one others header []

@[simp] theorem data_length : (data one others ds).length = 4+n*ds.length := by
  simp [jointData,header]
  omega

theorem lands : run first (data one others ds) =
    Index.entry (digit (finish one others ds 0)).val := by
  rw [jointData,Feedback.append,launched,(execute one others ds 0).1]
  exact (Index.represented _).symm

theorem charged (s : Bool) : (charge s first (data one others ds) : Int) = cost one others ds s := by
  rw [jointData,charge_append,launched,Int.natCast_add,(execute one others ds 0).2]
  have openPrice : charge s first header = 2 := by cases s <;> rfl
  rw [openPrice,cost]
  dsimp only
  omega

theorem recover_bills {box : Lookup} {cl er dc de l r : Nat}
    (left : (cl : Int) = cost one others ds false + l)
    (right : (er : Int) = cost one others ds true + r)
    (obs : Drain.decode box full dc de = some (digit (finish one others ds 0),l,r)) :
    recover box ds.length b j cl er dc de =
      some (finish one others ds 0,bill one others ds false 0,bill one others ds true 0) := by
  have hl : l ≤ cl := by rw [← charged] at left; omega
  have hr : r ≤ er := by rw [← charged] at right; omega
  unfold cost at left right
  simp [recover,obs,digit,hl,hr]
  omega

/-- One occurrence can make either decision. If the host knows
correlations between occurrences it may need a smaller budget. -/
def price (d : Command α n b j) (s z : Bool) (q : Digit) :=
  (money b j s + d.fee z s q).toNat

inductive Path (s : Bool) : List (Command α n b j) → Digit → Nat → Prop
  | nil (q) : Path s [] q 0
  | cons {d ds q m} (z : Bool) : Path s ds (d.action z q) m →
      Path s (d :: ds) q (d.price s z q + m)

/-- Backwards evaluation over the five possible starting digits. -/
def extremum (op : Nat → Nat → Nat) (s : Bool) :
    List (Command α n b j) → Digit → Nat
  | [], _ => 0
  | d::rest, q =>
    op (d.price s false q + extremum op s rest (d.action false q))
       (d.price s true q + extremum op s rest (d.action true q))

def credits (s : Bool) := 3 + extremum max s ds 0
def reserve (s : Bool) := 1 + extremum max s ds 0 - extremum min s ds 0
def deadline := max (6*reserve ds false+5) (12*reserve ds true+10)

variable {ds} {s : Bool} {q : Digit} {m : Nat}

theorem price_eq (d : Command α n b j) (s z : Bool) (q : Digit) :
    d.price s z q = charge s (phase q) (d.test.pick z) := by
  unfold price
  rw [← (sound d z q).2 s, Int.toNat_natCast]

theorem Path.range (ok : Path s ds q m) :
    extremum min s ds q ≤ m ∧ m ≤ extremum max s ds q := by
  induction ok
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  rename_i d rest a k z path ih
  cases z <;> rw [extremum,extremum] <;> omega

theorem reaches (op : Nat → Nat → Nat) (law : ∀ x y, op x y = x ∨ op x y = y)
    (s : Bool) (ds : List (Command α n b j)) (q : Digit) :
    Path s ds q (extremum op s ds q) := by
  induction ds generalizing q
  · exact .nil q
  rename_i d rest ih
  rw [extremum]
  rcases law (d.price s false q + extremum op s rest (d.action false q))
    (d.price s true q + extremum op s rest (d.action true q)) with eq | eq
  · rw [eq]
    exact .cons false (ih _)
  rw [eq]
  exact .cons true (ih _)

theorem actual (s : Bool) (ds : List (Command α n b j)) (q : Digit) :
    Path s ds q (charge s (phase q) (line one others ds)) := by
  induction ds generalizing q
  · rw [empty]
    exact .nil _
  rename_i d rest ih
  rw [step,charge_append,← price_eq,(sound d _ q).1]
  exact .cons _ (ih _)

theorem limits (ds : List (Command α n b j)) (s : Bool) :
    1 ≤ reserve ds s ∧ ∀ m, Path s ds 0 m →
      2 + m < credits ds s ∧ credits ds s ≤ 2 + m + reserve ds s := by
  have lo := reaches min (by intro x y; omega) s ds 0
  constructor
  · have := lo.range
    unfold reserve
    omega
  intro m path
  have := path.range
  unfold credits reserve
  omega

theorem optimal (ds : List (Command α n b j)) (s : Bool) (budget width : Nat)
    (enough : ∀ m, Path s ds 0 m → 2+m < budget ∧ budget ≤ 2+m+width) :
    credits ds s ≤ budget ∧ reserve ds s ≤ width := by
  have lo := enough _ (reaches min (by intro x y; omega) s ds 0)
  have hi := enough _ (reaches max (by intro x y; omega) s ds 0)
  unfold credits reserve
  omega

theorem allowance (ds : List (Command α n b j)) (s : Bool) :
    ∃ l, 1 ≤ l ∧ l ≤ reserve ds s ∧
      credits ds s = charge s first (data one others ds) + l := by
  have pre : charge s first header = 2 := by cases s <;> rfl
  have cost := (limits ds s).2 _ (actual one others s ds 0)
  rw [jointData,charge_append,pre,launched]
  refine ⟨credits ds s - (2 + charge s (phase 0) (line one others ds)),?_⟩
  omega

variable (ds)
variable {a t : Nat} {p d : Program} {h : Pair a p d}

def endTime (t : Nat) := t+4+4*(4+n*ds.length)

def Result (box : Lookup) (h : Pair a p d) (t : Nat) :=
  (∃ x y, max x y ≤ deadline ds ∧ Observed h (endTime ds t) x y) ∧
    ∀ x y, Observed h (endTime ds t) x y →
      recover box ds.length b j (credits ds false) (credits ds true) x y =
        some (finish one others ds 0, bill one others ds false 0, bill one others ds true 0)

/-- No terminal query. Supplies and deadline are independent of
the participant list and the answers. -/
theorem runProgram {box : Lookup} (ok : Correct) (table : Fits box) (cfg : Config p d)
    (left : Armed c h.left t 0) (right : Armed e h.right t 0) (go : Wired h t true)
    (line : Symbols h (t+4) (data one others ds))
    (cl : (h.left.state (t+2)).remaining.toNat = credits ds false)
    (er : (h.right.state (t+2)).remaining.toNat = credits ds true)
    (idle : Clear h (endTime ds t) (deadline ds)) : Result one others ds box h t := by
  obtain ⟨l,pl,hl,al⟩ := allowance one others ds false
  obtain ⟨r,pr,hr,ar⟩ := allowance one others ds true
  let i := digit (finish one others ds 0)
  have limit := Drain.budget ok i hl hr
  have answer := Drain.closed ok table cfg left right go line (cl.trans al) (er.trans ar) pl pr
    (lands one others ds) (Drain.panel.2.2.2 _) (by rw [data_length]; exact idle) limit
  rw [data_length] at answer
  refine ⟨⟨_,_,limit,answer.1⟩,?_⟩
  intro x y seen
  apply recover_bills one others ds _ _ (answer.2 x y seen)
  · rw [← charged]
    omega
  rw [← charged]
  omega

theorem Path.length {ds : List (Command α n b j)} (path : Path s ds q m) : m ≤ n*ds.length := by
  induction path
  · simp
  rename_i d rest i k z sub ih
  have len := Weight.length s i (d.test.pick z)
  rw [← price_eq, Question.span, d.valid.1] at len
  rw [List.length_cons, Nat.mul_succ]
  omega

theorem fits (i : α) (s : Bool) (txFits : 1+(input ds i).length ≤ 65535) :
    3 ≤ credits ds s ∧ credits ds s ≤ 65533 := by
  have := (reaches max (by intro x y; omega) s ds 0).length
  rw [input_length] at txFits
  unfold credits
  omega

end Pinwheel.Collective.Feedback.Choice.Command
