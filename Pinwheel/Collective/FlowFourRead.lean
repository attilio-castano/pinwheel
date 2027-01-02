import Pinwheel.Collective.FlowFourTable

/-! A late question can be read and then undone. The reported membership
continues to be available to the next interaction. -/
namespace Pinwheel.Collective.Flow.Four

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {s : Pool ι}
  {x y a d : Mask ι} {b : Bool}

def sampleMask (j t : Nat) : Pair :=
  if t = j then ⟨false,true⟩ else empty

def check (a : Mask ι) : List (Cmd ι) := [.question a,.question nobody]

variable {w : List (Cmd ι)} {t : Nat}

theorem sample_cost (xs : List Pair) (v z : Pair) (t : Nat) :
    total (sampleMask (t+12*xs.length)) t (xs++[v,z]) = xs.length+1+v.right.toNat := by
  induction xs generalizing t
  · simp [total,sampleMask,meets,empty,Nat.add_comm]
  rename_i h xs ih
  have e : t+12*(xs.length+1) = t+12+12*xs.length := by omega
  have k : sampleMask (t+12+12*xs.length) t = empty := if_neg (by omega)
  rw [List.cons_append,total,List.length_cons,e,k,ih]
  simp [meets,empty]
  omega

theorem checked (c : Covers g) : run g (enroll x) (check a) = enroll x := by
  have h : view (run g (enroll x) (check a)) = (x,nobody) := by
    rw [model c,encoded]
    simp [check,next,yes,offer,nobody]
  rw [←restore (s:=run _ _ _),h]; rfl

theorem answer : (answers g (lower (.question a)).emit (enroll x)).right = seen g x a := by
  rw [lower,Core.query,late,←offered,encoded]; rfl

theorem read (c : Covers g) (m : Moves g (forget initial) (tape w) (enroll x))
    (a : Mask ι) (t : Nat) :
    ∃ z, Realizes g (forget initial) (tape (w ++ check a)) z ∧ z.finish = enroll x ∧
      total (sampleMask (t+12*w.length)) t z.words = w.length+1+(seen g x a).toNat := by
  obtain ⟨r,h,e⟩ := m
  have k : Valid (tape (check a)) := Core.valid
  have u := h.thenDo (ordered_macro k)
  rw [show tape (w++check a) = tape w ++ tape (check a) by simp [tape]]
  refine ⟨_,u,?_,?_⟩
  · simp only [append,e]
    exact checked c
  rw [show w.length = r.words.length from cost.symm.trans h.size.symm]
  simp only [append,e,Flow.run,check,tape,List.map_cons,List.map_nil]
  rw [sample_cost,answer]

open Program.StreamingReady Pipeline Colors

variable {n p d : Nat} {z : SetOf n} {f : SetOf n → SetOf n} {q : Fin n}
  {board : Inhibit.Board p (Fin n)} {u v : Program} {h : Execution p u} {rx : Execution d v}

def circuit (f : SetOf n → SetOf n) (z : SetOf n) (q : Fin n) :=
  tape (prefixCode f z ++ check (solo q))

theorem duration : (circuit f z q).length ≤ (18*n+36)*2^n + 7 := by
  have p := slots (f:=f)
  rw [circuit,cost,List.length_append,←cost (w:=prefixCode f z),width]
  rw [show (check (solo q)).length = 2 by rfl]
  omega

theorem device {w : List (Action (Fin n))} (code : w = circuit f z q)
    (fit : Given board (List.finRange n) t w)
    (cl : Duplex.Clear board (List.finRange n) (stop t w.length) w.length)
    (st : Still board (List.finRange n) (stop t w.length) w.length)
    (meter : CounterAt board (List.finRange n) h (sampleMask (t+12*(prefixCode f z).length)) t w)
    (policy : Policy h rx t w.length (fun k => k = w.length)) :
    Moves (List.finRange n) (forget initial) w (enroll (f z)) ∧
    Cadence.Sample rx (t+1)
      (stamp t w.length ((prefixCode f z).length+1+(f z q).toNat)) (f z q = true) := by
  subst w
  obtain ⟨r,a,b,k⟩ := read List.mem_finRange (begin_table (x:=z) (f:=f)) (solo q) t
  refine ⟨⟨r,a,b⟩,?_⟩
  have s := (a.physical fit cl st meter policy).2.2
  rw [k,solo_seen List.mem_finRange] at s
  have e : (prefixCode f z).length+1+(f z q).toNat = (circuit f z q).length ↔ f z q = true := by
    rw [circuit,cost,List.length_append]
    cases f z q <;> simp [check]
  rwa [e] at s

end Pinwheel.Collective.Flow.Four
