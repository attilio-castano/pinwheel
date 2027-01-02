import Pinwheel.Collective.OpportunityRound

/-! Concatenate arbitrary rounds. There is no intervening load, blank or readout. -/
namespace Pinwheel.Collective.Opportunity

open Standings (Field Member Live Early label)
open Duplex (Action Pair States Phase Offer play initial off)

variable {ι : Type} {g : List ι} {i : ι} {a h : Field ι} {t : States ι}
  {v : Round ι} {vs xs ys : List (Round ι)} {k r u : Nat}

def body (h : Field ι) (vs : List (Round ι)) := vs.flatMap (actions h)

def tape (h a : Field ι) (vs : List (Round ι)) :=
  Standings.load Standings.always a :: body h vs

def length : List (Round ι) → Nat
  | [] => 0
  | v::vs => v.bits.length+1 + length vs

def Valid (g : List ι) (h : Field ι) (vs : List (Round ι)) :=
  ∀ v ∈ vs, Legal g h v

def pool (g : List ι) (a : Field ι) (vs : List (Round ι)) :=
  vs.foldl (after g) a

def replies (g : List ι) (a : Field ι) : List (Round ι) → List Pair
  | [] => []
  | v::vs => message g a v ++ replies g (after g a v) vs

/-- The number of visits plus one if still active afterwards. -/
def receipt (g : List ι) (a : Field ι) : List (Round ι) → ι → Nat
  | [],i => (a i).toNat
  | v::vs,i => (a i).toNat + receipt g (after g a v) vs i

def execute (g : List ι) (h : Field ι) (t : States ι) (vs : List (Round ι)) :=
  play g t (body h vs)

theorem compiled_length : (body h vs).length = length vs := by
  induction vs
  · rfl
  rename_i v vs ih
  rw [body,List.flatMap_cons,List.length_append,slots,←body,ih,length]

theorem tape_size : (tape h a vs).length = length vs+1 := by
  rw [tape,List.length_cons,compiled_length]

theorem pool_cons : pool g a (v::vs) = pool g (after g a v) vs := by
  rfl

theorem Valid.cons (z : Valid g h (v::vs)) : Legal g h v ∧ Valid g h vs := by
  simpa [Valid] using z

theorem eliminated (p : a i = false) :
    pool g a vs i = false ∧ receipt g a vs i = 0 := by
  induction vs generalizing a
  · exact ⟨p,by simp [receipt,p]⟩
  rename_i v vs ih
  have e : after g a v i = false := by simp [after,p]
  rw [pool_cons,receipt,(ih e).2,p]
  exact ⟨(ih e).1,rfl⟩

theorem earlier (p : pool g a vs i = true) : a i = true := by
  cases e : a i
  · exact Bool.noConfusion (p.symm.trans (eliminated e).1)
  · rfl

theorem compose :
    body h (xs++ys) = body h xs ++ body h ys ∧
    length (xs++ys) = length xs + length ys ∧
    pool g a (xs++ys) = pool g (pool g a xs) ys ∧
    replies g a (xs++ys) = replies g a xs ++ replies g (pool g a xs) ys ∧
    receipt g a (xs++ys) i + (pool g a xs i).toNat =
      receipt g a xs i + receipt g (pool g a xs) ys i := by
  induction xs generalizing a
  · simp [body,pool,length,replies,receipt,Nat.add_comm]
  rename_i v xs ih
  obtain ⟨b,n,p,u,z⟩ := ih (a:=after g a v)
  refine ⟨by simp [body],?_,?_,?_,?_⟩
  · simp only [List.cons_append,length,n,Nat.add_assoc]
  · rw [List.cons_append,pool_cons,p,pool_cons]
  · rw [List.cons_append,replies,u,replies,pool_cons,List.append_assoc]
  · rw [List.cons_append,receipt,pool_cons,receipt,Nat.add_assoc,z,Nat.add_assoc]

theorem complete (m : pool g a vs i = true) : receipt g a vs i = vs.length+1 := by
  induction vs generalizing a
  · rw [receipt,earlier m]; rfl
  rename_i v vs ih
  rw [receipt,earlier m,ih (by exact m),List.length_cons]
  simp [Nat.add_comm]

theorem at_exit (m : pool g a xs i = true) (b : remains g (pool g a xs) v i = false) :
    receipt g a (xs ++ v::ys) i = xs.length+1 := by
  have e : after g (pool g a xs) v i = false := by simp [after,b]
  have q := (compose (g:=g) (a:=a) (xs:=xs) (ys:=v::ys) (h:=a) (i:=i)).2.2.2.2
  rw [complete m,receipt,m,(eliminated e).2] at q
  simpa using q

theorem event (m : a i = true) (c : pool g a vs i = false) :
    ∃ xs v ys, vs = xs ++ v::ys ∧ pool g a xs i = true ∧ remains g (pool g a xs) v i = false := by
  induction vs generalizing a
  · exact Bool.noConfusion (m.symm.trans c)
  rename_i v vs ih
  cases b : remains g a v i
  · exact ⟨[],v,vs,rfl,m,b⟩
  have p : after g a v i = true := by simp [after,m,b]
  obtain ⟨xs,u,ys,e,m0,q⟩ := ih p c
  exact ⟨v::xs,u,ys,by rw [e,List.cons_append],m0,q⟩

theorem meanings :
    (receipt g a vs i = 0 ↔ a i = false) ∧
    (receipt g a vs i = vs.length+1 ↔ pool g a vs i = true) ∧
    (receipt g a vs i = k+1 ∧ k < vs.length ↔
      ∃ xs v ys, vs = xs ++ v::ys ∧ xs.length = k ∧ pool g a xs i = true ∧
        remains g (pool g a xs) v i = false) := by
  have f : receipt g a vs i = 0 → a i = false := by
    cases vs <;> cases e : a i <;> simp [receipt,e]
  refine ⟨⟨f,fun e => (eliminated e).2⟩,⟨?_,complete⟩,⟨?_,?_⟩⟩
  · intro e
    cases p : pool g a vs i
    · cases b : a i
      · rw [(eliminated b).2] at e; omega
      obtain ⟨xs,v,ys,rfl,m,q⟩ := event b p
      rw [at_exit m q,List.length_append,List.length_cons] at e
      omega
    · rfl
  · rintro ⟨u,b⟩
    have on : a i = true := by
      cases y : a i
      · rw [(eliminated y).2] at u; omega
      · rfl
    have retired : pool g a vs i = false := by
      cases w : pool g a vs i
      · rfl
      · rw [complete w] at u; omega
    obtain ⟨xs,v,ys,rfl,m,q⟩ := event on retired
    rw [at_exit m q] at u
    exact ⟨xs,v,ys,rfl,by omega,m,q⟩
  · rintro ⟨xs,v,ys,rfl,rfl,m,q⟩
    rw [at_exit m q,List.length_append,List.length_cons]
    omega

theorem forward : execute g h t (v::vs) = Duplex.chain (run g h t v)
    (execute g h (run g h t v).finish vs) := by
  unfold execute body
  rw [List.flatMap_cons,Duplex.concat]
  rfl

theorem execute_all (l : Ready g h a t) (z : Valid g h vs) :
    let x := execute g h t vs
    Ready g h (pool g a vs) x.finish ∧ x.words = replies g a vs ∧
    ∀ i ∈ g, h i = false → Standings.cost g t (body h vs) i + (pool g a vs i).toNat =
      receipt g a vs i := by
  induction vs generalizing a t
  · exact ⟨l,rfl,fun i _ _ => Nat.zero_add _⟩
  rename_i v vs ih
  have k := ih (l.next z.cons.1) z.cons.2
  dsimp only at k ⊢
  rw [forward,pool_cons,Duplex.chain]
  refine ⟨k.1,?_,?_⟩
  · rw [k.2.1,announces z.cons.1 l,replies]
  · intro i m no
    rw [body,List.flatMap_cons,Standings.append,(finish z.cons.1 l m no).2,←body,
      Nat.add_assoc,←run,k.2.2 i m no,receipt]

structure Start (g : List ι) (h a : Field ι) : Prop where
  somebody : ∃ i ∈ g, h i = true
  enabled : ∀ i ∈ g, h i = true → a i = true

def loaded (g : List ι) (a : Field ι) := Standings.enter g Standings.always a

def transcript (g : List ι) (a : Field ι) (vs : List (Round ι)) :=
  Pair.mk true false :: replies g a vs

/-- r and u are the spare credits read from the relay and detector clocks. -/
def read (n r u : Nat) := r+u+1-n

theorem Start.ready (e : Start g h a) : Ready g h a (loaded g a) := by
  refine ⟨?_,e.enabled⟩
  intro i m
  have hi : Member g Standings.always i := ⟨m,rfl⟩
  cases b : a i <;> simp [loaded,Checkpoint.phase,Standings.enter,Live,Early,Standings.start hi,b]

theorem announcement (e : Start g h a) (z : Valid g h vs) :
    (play g initial (tape h a vs)).words = transcript g a vs := by
  obtain ⟨i,m,_⟩ := e.somebody
  have w : Duplex.vote g (Standings.load Standings.always a) initial = ⟨true,false⟩ := by
    have b : (Duplex.vote g (Standings.load Standings.always a) initial).right = false := by
      simp [Duplex.vote,Duplex.offers,Standings.load,Duplex.state,initial,off]
    exact congr (congrArg Pair.mk (Standings.loadA ⟨m,rfl⟩)) b
  exact congr (congrArg List.cons w) (execute_all e.ready z).2.1

theorem decoding (e : Start g h a) (z : Valid g h vs) (m : i ∈ g) (no : h i = false) :
    let w := tape h a vs
    read w.length (Standings.rLeft g w i) (Standings.dLeft g w i) = receipt g a vs i := by
  obtain ⟨ready,_,counts⟩ := execute_all e.ready z
  have x := counts i m no
  have endbit : off ((play g initial (tape h a vs)).finish i) = !(pool g a vs i) :=
    off_phase (ready.phase i m)
  have b := Standings.readCost g (tape h a vs) i
  dsimp only at b ⊢
  have quiet : Standings.cost g initial (tape h a vs) i =
      Standings.cost g (loaded g a) (body h vs) i := Nat.zero_add _
  rw [quiet,endbit] at b
  unfold read Standings.rLeft Standings.dLeft
  cases w : pool g a vs i <;> simp [w] at b x <;> omega

open Program.StreamingReady Pipeline
open Duplex (stop stamp)
open Inhibit (Board fetched endTX)

variable {depth height start : Nat} {b : Board depth ι} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout} {policy : Skew.Line}
  {mask : Nat → Pair}

/-- The meter may evaluate any fixed sequence of contact masks. -/
def address (g : List ι) (a : Field ι) (vs : List (Round ι))
    (mask : Nat → Pair) (start : Nat) :=
  Duplex.total mask start (transcript g a vs)

def ResultAt (b : Board depth ι) (start n : Nat) (i : ι) (j : Nat) :=
  ∃ r u, fetched (b.r i) (stop start n + r*4+4) ∧
    fetched (b.d i) (endTX (stop start n) n + u*12+4) ∧ read n r u = j

/-- A single RX, two public contacts per slot and local receipts without any
    global input at a decoder. The initial load adds exactly one active slot. -/
theorem physical (e : Start g h a) (z : Valid g h vs)
    (ready : Duplex.Given b g start (tape h a vs))
    (clear : Duplex.Clear b g (stop start (length vs+1)) (length vs+1))
    (still : Duplex.Still b g (stop start (length vs+1)) (length vs+1))
    (conf : Duplex.CounterAt b g meter mask start (tape h a vs))
    (query : Duplex.Policy meter rx start (length vs+1) policy) :
    let n := length vs+1
    let k := address g a vs mask start
    Duplex.observed b g start (n+1) = transcript g a vs ++ [Duplex.empty] ∧
    Cadence.Sample rx (start+1) (stamp start n k) (policy k) ∧
    ∀ i ∈ g, h i = false → ResultAt b start n i (receipt g a vs i) := by
  rw [←tape_size (h:=h) (a:=a)] at clear still query ⊢
  obtain ⟨obs,dates,sample⟩ := Duplex.physical ready clear still conf query
  rw [announcement e z] at obs sample
  refine ⟨obs,sample,?_⟩
  intro i m no
  exact ⟨_,_,dates.relays i m,dates.detectors i m,decoding e z m no⟩

end Pinwheel.Collective.Opportunity
