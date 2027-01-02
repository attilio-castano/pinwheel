import Pinwheel.Collective.FlowReturnWires

/-! The installer need not know the address. Only a pulse chooses a page. -/
namespace Pinwheel.Collective.Flow.Return

open Program.StreamingReady Pipeline Cycle Sink Duplex
open Inhibit (relay detector out sense Board Counter plus reserve fixed Prepared exactCredit)
open SelfClock (raw)

variable {g : List Nat} {s : States Nat} {u : Action Nat} {w : List (Action Nat)}
  {a n t k i j m z : Nat} {b : Board a Nat} {ext : Nat → Nat → Bool}
  {r d : Counter Nat}
variable {l r0 : List (Nat → Bool)} {x : Nat → Bool}

/-- Every page is passive. The only data from the provider is ext. -/
def book (n : Nat) (g : List Nat) (table : List (Nat → Bool)) :=
  table.map (page n false) ++ g.map appear

def unused (n : Nat) (w : List (Action Nat)) :=
  ∀ u ∈ w, u.offer n = .silent ∧ u.drop n = Duplex.empty

theorem Joined.change {line : Nat → Bool} (fresh : n ∉ g)
    (z : Joined b g t (page n false x) line) : Joined b g t (page n true x) line := by
  constructor
  · intro i key j e
    have away : i ≠ n := fun y => fresh (y ▸ key)
    simpa [page,pull,away] using z.relayY i key j e
  intro i key j e
  have away : i ≠ n := fun y => fresh (y ▸ key)
  simpa [page,pull,low,away] using z.detectY i key j e

theorem program (fresh : n ∉ g)
    (z : connected b g ext t m (Duplex.close (book n g (l ++ x :: r0)))) :
    connected b g ext t m (Duplex.close (directory n g l x r0)) := by
  induction l generalizing t m
  · simp only [book,directory,Duplex.close,List.nil_append,List.map_nil,List.map_cons,
       List.cons_append,connected] at z ⊢
    exact ⟨z.1.change fresh,z.2⟩
  rename_i y l ih
  simp only [book,directory,Duplex.close,List.cons_append,List.map_cons,connected] at z ⊢
  exact ⟨z.1,ih z.2⟩

theorem size_eq : (book n g (l ++ x :: r0)).length = (directory n g l x r0).length := by
  simp [book,directory]

theorem Installed.change (fresh : n ∉ g)
    (z : Installed b g ext t (book n g (l ++ x :: r0))) :
    Installed b g ext t (directory n g l x r0) := by
  exact ⟨size_eq ▸ z.relays,size_eq ▸ z.detectors,program fresh z.wires⟩

theorem unused.after (ok : unused n w) (past : k < m) : oneAt n k m w := by
  induction w generalizing m
  · trivial
  rename_i u w ih
  obtain ⟨v,h⟩ := ok u List.mem_cons_self
  exact ⟨⟨by rw [v,if_neg (by omega)],h,by omega⟩,
    ih (fun q r => ok q (List.mem_cons_of_mem _ r)) (by omega)⟩

theorem silent_book (fresh : n ∉ g) : unused n (Duplex.close (book n g r0)) := by
  intro u h
  simp only [Duplex.close,book,List.mem_append,List.mem_singleton,List.mem_map] at h
  rcases h with ((⟨y,_,rfl⟩|⟨i,key,rfl⟩)|rfl)
  · simp [page,Duplex.empty]
  · have ne : n ≠ i := fun e => fresh (e.symm ▸ key)
    simp [appear,ne,Duplex.empty]
  exact ⟨rfl,rfl⟩

theorem enabled (fresh : n ∉ g) :
    oneAt n (m+l.length) m (Duplex.close (directory n g l x r0)) := by
  induction l generalizing m
  · simp only [directory,Duplex.close,List.map_nil,List.nil_append,List.cons_append,List.length_nil,
      Nat.add_zero,oneAt]
    refine ⟨⟨?_,?_,fun _ => ⟨rfl,rfl⟩⟩,(silent_book fresh).after (by omega)⟩
    · simp [page]
    · simp [page,Duplex.empty]
  rename_i y l ih
  simp only [directory,Duplex.close,List.map_cons,List.cons_append,oneAt,List.length_cons]
  refine ⟨⟨?_,?_,by omega⟩,?_⟩
  · simp [page]
  · simp [page,Duplex.empty]
  rw [show m+(l.length+1)=m+1+l.length by omega]
  exact ih

theorem Installed.read (fresh : n ∉ g)
    (z : Installed b g ext t (book n g (l ++ x :: r0)))
    (q : Emits b g t (book n g (l ++ x :: r0)).length)
    (select : Delivers ext l.length) :
    Signal.Pulses g (Signal.track b) (Signal.label (n::g) (directory n g l x r0))
      (Signal.origin t (book n g (l ++ x :: r0)).length 0) 12 12 := by
  rw [size_eq] at q ⊢
  apply (z.change fresh).emits _ select q
  simpa using enabled (l:=l) (x:=x) (r0:=r0) (m:=0) fresh

end Pinwheel.Collective.Flow.Return
