import Pinwheel.Collective.CheckpointDrive

/-! One silence per active round.

A local program can bid, listen for a required bit before the last comparison,
or wait. Bidders with the highest word and listeners failing their checks are
retired together. The state of every other active participant is ready for
any of the three roles next time. See `finish`, `Ready.next` and `announces`. -/
namespace Pinwheel.Collective.Opportunity

open Standings (Field Member Live Early label)
open Duplex (Action Pair States Phase Offer play initial off)
open Checkpoint (Entry Test Result)

variable {ι : Type} {g : List ι} {i j : ι} {c o a h : Field ι}
  {s t : States ι} {ps : List (Entry ι)} {p : Entry ι}
  {us : List (Field ι)} {bs cs : List Bool} {r : Result} {d n : Nat}

/-- A test for a specific row. The last bit is reserved for stopping.
    Before it, look for a high at any selected position. -/
def gate (b : Bool) : List Bool → List Test
  | [] => [⟨b,false,true⟩]
  | x::xs => ⟨b,x,false⟩ :: gate true xs

def wait (d : Nat) := List.replicate d (Test.mk true false false)

def accepts (cs bs : List Bool) := (cs.zipWith (· && ·) bs).any id

def Fee (r : Result) := r.unspent + (!r.pass).toNat = r.paid+1

theorem gate_fee (b : Bool) : let x := Checkpoint.row (gate b cs) bs
    x.pass = accepts cs bs ∧ x.unspent + (!x.pass).toNat = x.paid+(!b).toNat := by
  induction cs generalizing b bs
  · cases b <;> exact ⟨rfl,rfl⟩
  rename_i v cs ih
  have a := ih (bs:=bs.tail) true
  dsimp only at a ⊢
  simp only [gate, Checkpoint.row, Bool.false_eq_true, if_false]
  have e : accepts (v::cs) bs = ((bs.headD false && v) || accepts cs bs.tail) := by
    cases bs <;> simp [accepts,Bool.and_comm]
  rw [e]
  cases w : bs.headD false && v
  · simp only [Bool.false_eq_true,if_false,Bool.false_or,Checkpoint.enter,a.1]
    rw [←a.1,true_and,Nat.add_assoc,a.2]
    cases b <;> simp [Nat.add_comm]
  · cases b <;> simp

theorem wait_row : Checkpoint.row (wait d) bs = ⟨true,d,d+1⟩ := by
  induction d generalizing bs
  · rfl
  rename_i d ih
  unfold wait
  rw [List.replicate_succ, Checkpoint.row]
  rw [←wait]
  simp [ih,Checkpoint.enter,Nat.add_comm]

theorem price_gate : Fee (Checkpoint.row (gate false cs) bs) := by
  exact (gate_fee false).2

theorem price_wait : Fee (Checkpoint.row (wait d) bs) := by
  rw [wait_row]
  rfl

inductive Role
  | bid
  | check (mask : List Bool)
  | idle
  deriving DecidableEq, Repr

structure Round (ι : Type) where
  bits : List (Field ι)
  role : ι → Role

variable {v : Round ι} {w : Role}

def program (d : Nat) : Role → List Test
  | .check mask => gate false mask
  | _ => wait d

def allows (w : Role) (bs : List Bool) :=
  match w with
  | .check mask => accepts mask bs
  | _ => true

def bids (v : Round ι) (i : ι) := v.role i == .bid

def monitors (h : Field ι) (v : Round ι) (i : ι) := !h i && !bids v i

def tests (v : Round ι) (i : ι) := program v.bits.length (v.role i)

def entries (v : Round ι) :=
  Checkpoint.build (Standings.mark Standings.always v.bits) (tests v)

structure Legal (g : List ι) (h : Field ι) (v : Round ι) : Prop where
  cover : ∃ i ∈ g, h i = true
  reserved : ∀ i ∈ g, h i = true → v.role i = .idle
  zero : ∀ i ∈ g, bids v i = true → Standings.hasZero v.bits i = true
  width : ∀ i ∈ g, ∀ mask, v.role i = .check mask → v.bits.length = mask.length+1

theorem gate_length (b : Bool) : (gate b cs).length = cs.length+1 := by
  induction cs generalizing b
  · rfl
  · simp [gate, *]

theorem local_fee : let x := Checkpoint.row (program d w) bs
    x.pass = allows w bs ∧ Fee x := by
  cases w
  · exact ⟨by simp [program,wait_row,allows],price_wait⟩
  · exact ⟨(gate_fee false).1,price_gate⟩
  · exact ⟨by simp [program,wait_row,allows],price_wait⟩

theorem Legal.roles (z : Legal g h v) : Assignment.Roles g (bids v) (monitors h v) := by
  constructor
  · intro i _ q
    simpa using (Bool.and_eq_true_iff.mp q).2
  · obtain ⟨i,m,k⟩ := z.cover
    exact ⟨i,m,by simp [bids,z.reserved i m k],by simp [monitors,k]⟩

theorem columns : Checkpoint.keys (entries v) = Standings.mark Standings.always v.bits := by
  exact Checkpoint.buildKeys

theorem entry_length : (entries v).length = v.bits.length := by
  rw [entries,Checkpoint.buildLength,Standings.valid.1]

theorem entry_key : Standings.Same v.bits.length (label v.bits) (Checkpoint.keys (entries v)) := by
  rw [columns]
  exact Standings.valid

theorem Legal.compile (z : Legal g h v) (m : i ∈ g) :
    (entries v).map (Checkpoint.command i) = tests v i := by
  apply Checkpoint.compiled
  rw [Standings.valid.1,tests]
  cases e : v.role i
  · simp [program,wait]
  · simp [program,gate_length,z.width i m _ e]
  · simp [program,wait]

/-- The fixed field h reserves the permanent cover. The variable field a
    is the mathematical set of ports that can still be used. -/
structure Ready (g : List ι) (h a : Field ι) (t : States ι) : Prop where
  phase : ∀ i ∈ g, Checkpoint.phase t i (a i)
  present : ∀ i ∈ g, h i = true → a i = true

/-- An auxiliary ordinary contest in which every non-bidder acts as cover. -/
def baseline (v : Round ι) (t : States ι) : States ι :=
  fun i => if bids v i then t i else .live

def roster (g : List ι) (a : Field ι) (v : Round ι) :=
  Standings.roster g (bids v) a v.bits.length (label v.bits)

def winner (g : List ι) (a : Field ι) (v : Round ι) := (roster g a v).headD 0

def observed (g : List ι) (a : Field ι) (v : Round ι) :=
  Listen.encode v.bits.length (winner g a v)

def remains (g : List ι) (a : Field ι) (v : Round ι) (i : ι) :=
  if bids v i then label v.bits i != winner g a v
  else allows (v.role i) (observed g a v)

def after (g : List ι) (a : Field ι) (v : Round ι) : Field ι :=
  fun i => a i && remains g a v i

def actions (h : Field ι) (v : Round ι) :=
  (Checkpoint.round (entries v)).map (Checkpoint.action (bids v) (monitors h v))

def run (g : List ι) (h : Field ι) (t : States ι) (v : Round ι) :=
  play g t (actions h v)

theorem Ready.live (l : Ready g h a t) (m : i ∈ g) (e : a i = true) : Live t i := by
  simpa [Checkpoint.phase,e] using l.phase i m

theorem Ready.early (l : Ready g h a t) (m : i ∈ g) (e : a i = false) : Early t i := by
  simpa [Checkpoint.phase,e] using l.phase i m

theorem Ready.iff (l : Ready g h a t) (m : i ∈ g) : Live t i ↔ a i = true := by
  cases b : a i
  · rcases l.early m b with e|e <;> simp [Live,e]
  · exact iff_of_true (l.live m b) rfl

theorem Ready.link (l : Ready g h a t) :
    Assignment.Linked g (bids v) (monitors h v) (baseline v t) t := by
  constructor
  · intro i m e
    cases b : bids v i
    · have k : h i = true := by simpa [monitors,b] using e
      simpa [baseline,b,Live] using l.live m (l.present i m k)
    · simp [baseline,b]
  · intro i m e
    simp [baseline,Live,e]

theorem Ready.table (l : Ready g h a t) :
    Standings.Table g (bids v) (baseline v t) (label v.bits) (roster g a v) := by
  constructor
  · intro i m
    simp only [baseline,Live,Early,m.2,if_true]
    cases b : a i
    · exact .inr (l.early m.1 b)
    · exact .inl (l.live m.1 b)
  · exact (Standings.loaded (Standings.label_fit _)).order
  · intro n
    rw [roster,Standings.roster_mem (Standings.label_fit _)]
    refine exists_congr fun i => and_congr_right fun m => and_congr_left' ?_
    simp [baseline,m.2,Live]
    exact (l.iff m.1).symm

theorem Ready.top (l : Ready g h a t) :
    Standings.best g (bids v) (baseline v t) (Checkpoint.keys (entries v)) = winner g a v := by
  have r := l.table (v:=v)
  unfold winner
  cases e : roster g a v <;> rw [e] at r
  · exact Standings.emptyWin r.absent
  · exact r.max entry_key

theorem slots : (actions h v).length = v.bits.length+1 := by
  simp [actions,Checkpoint.round,entry_length]

theorem off_phase {b : Bool} (e : Checkpoint.phase t i b) : off (t i) = !b := by
  cases b
  · exact Standings.earlyOff e
  · rw [show t i = .live from e]
    rfl

/-- A listener's two costs determine its silence count even when the winning
    word changes the point at which it stops testing. -/
theorem paid_once (m : Live t i) (p : Checkpoint.Outcome (run g h t v) i (v.bits.length+1) r)
    (u : Fee r) : Standings.cost g t (actions h v) i = 1 := by
  have a := Standings.telescope g t (actions h v) i
  rw [slots,show t i = .live from m] at a
  change (run g h t v).relayHits i + (run g h t v).detectorHits i + _ + 0 =
    v.bits.length+1 + (off ((run g h t v).finish i)).toNat at a
  rw [off_phase p.1,p.2.1] at a
  unfold Fee at u
  have b := p.2.2
  omega

theorem check_step (z : Legal g h v) (l : Ready g h a t)
    (m : Member g (monitors h v) i) (e : a i = true) :
    Checkpoint.phase (run g h t v).finish i (after g a v i) ∧
    Standings.cost g t (actions h v) i = 1 := by
  have b := l.live m.1 e
  have x := Checkpoint.price z.roles m l.link b l.table entry_key
  rw [Checkpoint.receipt,z.compile m.1,entry_length] at x
  have y := local_fee (w:=v.role i) (d:=v.bits.length) (bs:=observed g a v)
  refine ⟨?_,paid_once b x y.2⟩
  rw [after,e,Bool.true_and,remains,z.roles.apart i m.1 m.2,if_neg (by decide),←y.1]
  exact x.1

/-- The auxiliary non-listening contest sees the same word. Recover its
    silence counts at all unmodified ports from the two billing identities. -/
theorem same_cost (z : Legal g h v) (l : Ready g h a t)
    (m : i ∈ g) (b : monitors h v i = false) :
    Standings.cost g t (actions h v) i =
      Standings.cost g (baseline v t) (Standings.roundSlots (bids v) (Checkpoint.keys (entries v))) i := by
  let es := Checkpoint.round (entries v)
  let w := es.map (Checkpoint.source (bids v))
  let u := es.map (Checkpoint.action (bids v) (monitors h v))
  have e := Checkpoint.shield (es:=es) z.roles l.link
  have left := Standings.telescope g t u i
  have right := Standings.telescope g (baseline v t) w i
  have f : (play g t u).finish i = (play g (baseline v t) w).finish i :=
    e.linked.original i m b
  have r : (play g t u).relayHits i = (play g (baseline v t) w).relayHits i := e.r i m b
  have d : (play g t u).detectorHits i = (play g (baseline v t) w).detectorHits i := e.d i m b
  have n : u.length = w.length := by simp [u,w]
  dsimp only at left right
  rw [f,r,d,n,(l.link (v:=v)).original i m b] at left
  have out : Standings.cost g t u i = Standings.cost g (baseline v t) w i := by omega
  unfold w es at out
  rw [Checkpoint.unroll] at out
  exact out

theorem bid_step (z : Legal g h v) (l : Ready g h a t)
    (m : Member g (bids v) i) (e : a i = true) :
    Checkpoint.phase (run g h t v).finish i (after g a v i) ∧
    Standings.cost g t (actions h v) i = 1 := by
  have n := z.roles.native m
  have h0 := (l.link (v:=v)).original i m.1 n
  have on := l.live m.1 e
  unfold Live at on
  rw [h0] at on
  have d := Checkpoint.follow (ps:=entries v) z.roles l.link
  change Checkpoint.phase (Checkpoint.first g (bids v) (monitors h v) t (entries v)).finish i _ ∧ _
  rw [after,e,Bool.true_and,remains,m.2,if_pos rfl,same_cost z l m.1 n,Standings.quietRound m]
  constructor
  · have k := Standings.nextRound (xs:=Checkpoint.keys (entries v)) l.table.clean m
    rw [entry_key.2,l.top] at k
    unfold Checkpoint.phase Live Early
    rw [d.original i m.1 n]
    by_cases eq : label v.bits i = winner g a v
    · simp [eq]
      exact (Standings.boundary _ m).resolve_left fun u => (k.mp u).2 eq
    · simp only [bne_iff_ne.mpr eq,if_true]
      exact k.mpr ⟨on,eq⟩
  · rw [columns,Standings.bill m on,z.zero i m.1 m.2]
    rfl

theorem off_step (q : Early t i) :
    Early (run g h t v).finish i ∧ Standings.cost g t (actions h v) i = 0 := by
  have a : Standings.Frozen g i (actions h v) := by
    apply Standings.freeze
    intro u m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    cases y <;> rfl
  exact ⟨(a t q).1,(a t q).2.1⟩

/-- One active port, any role. This is the local accounting rule used by
    the compiler for the whole sequence. -/
theorem finish (z : Legal g h v) (l : Ready g h a t) (m : i ∈ g) (no : h i = false) :
    Checkpoint.phase (run g h t v).finish i (after g a v i) ∧
    Standings.cost g t (actions h v) i = (a i).toNat := by
  cases e : a i
  · rw [after,e,Bool.false_and]
    exact off_step (l.early m e)
  cases b : bids v i
  · exact check_step z l ⟨m,by simp [monitors,no,b]⟩ e
  · exact bid_step z l ⟨m,b⟩ e

theorem steady (z : Legal g h v) (l : Ready g h a t) (m : i ∈ g) (yes : h i = true) :
    Live (run g h t v).finish i ∧ after g a v i = true := by
  have no : bids v i = false := by simp [bids,z.reserved i m yes]
  have n : monitors h v i = false := by simp [monitors,yes]
  have v0 := Checkpoint.follow (ps:=entries v) z.roles l.link
  constructor
  · change (Checkpoint.first g (bids v) (monitors h v) t (entries v)).finish i = .live
    rw [v0.original i m n]
    exact v0.cover i m no
  · simp [after,l.present i m yes,remains,no,z.reserved i m yes,allows]

theorem Ready.next (z : Legal g h v) (l : Ready g h a t) :
    Ready g h (after g a v) (run g h t v).finish := by
  constructor
  · intro i m
    cases k : h i
    · exact (finish z l m k).1
    · rw [(steady z l m k).2]
      exact (steady z l m k).1
  · exact fun i m k => (steady z l m k).2

theorem present (z : Assignment.Roles g c o) (l : Assignment.Linked g c o s t) :
    ∀ b ∈ (Checkpoint.run g c o t (ps.map some)).words, b.left = true := by
  induction ps generalizing s t
  · simp [Checkpoint.run,play]
  rename_i p ps ih
  intro b m
  change b ∈ Duplex.vote g (Checkpoint.action c o (some p)) t ::
    (Checkpoint.run g c o (Checkpoint.change g c o t (some p)) (ps.map some)).words at m
  rcases List.mem_cons.mp m with e|e
  · rw [e]
    exact Checkpoint.covered z l
  · exact ih (Checkpoint.advance z l) _ e

def message (g : List ι) (a : Field ι) (v : Round ι) :=
  ((observed g a v).map fun b => Pair.mk true b) ++ [⟨!(roster g a v).isEmpty,false⟩]

theorem first_bits (z : Legal g h v) (l : Ready g h a t) :
    (Checkpoint.run g (bids v) (monitors h v) t ((entries v).map some)).words =
      (observed g a v).map fun b => Pair.mk true b := by
  have e := Checkpoint.actual z.roles l.link l.table (entry_key (v:=v))
  rw [entry_length] at e
  unfold observed winner
  rw [←e,Checkpoint.heard,List.map_map]
  refine (List.map_id _).symm.trans ?_
  apply List.map_congr_left
  intro b m
  have u := present (ps:=entries v) z.roles l.link b m
  exact congrArg (fun x => Pair.mk x b.right) u

theorem last_bit (l : Ready g h a t) :
    Standings.closing g (bids v) (baseline v t) (Checkpoint.keys (entries v)) =
      ⟨!(roster g a v).isEmpty,false⟩ := by
  have r := l.table (v:=v)
  have e : (Standings.closing g (bids v) (baseline v t) (Checkpoint.keys (entries v))).left =
      !(roster g a v).isEmpty := by
    apply Bool.eq_iff_iff.mpr
    rw [Standings.report]
    cases b : roster g a v <;> rw [b] at r
    · simp [r.absent]
    · simp [r.on]
  exact congr (congrArg Pair.mk e) Standings.finalB

/-- The two scheduled contacts carry the winning word, even when it is zero.
    The final A distinguishes that case from having no bids. -/
theorem announces (z : Legal g h v) (l : Ready g h a t) :
    (run g h t v).words = message g a v := by
  have x := first_bits z l
  rw [(Checkpoint.shield z.roles l.link).words,Checkpoint.base,Checkpoint.project] at x
  have e := (Checkpoint.shield (es:=Checkpoint.round (entries v)) z.roles l.link).words
  rw [Checkpoint.base,Checkpoint.unroll,Standings.playRound.2,last_bit l] at e
  exact e.trans (congrArg (· ++ _) x)

end Pinwheel.Collective.Opportunity
