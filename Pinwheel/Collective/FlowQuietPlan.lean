import Pinwheel.Collective.FlowQuietLinks

/-! A candidate history for the outputs, obtained from the
mathematical choices. The host never takes this history as input. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open CellRun
open Return

variable (d : Setup) (l : Board) {t : Nat}

def route (d : Setup) (l : Board) : Join where
  left := Route.left d.aRule
    (fun i j => l.blockers (.jobA (.ofNat 6 i),1) (.jobA (.ofNat 6 j)))
    (fun i => l.usual (.jobA (.ofNat 6 i),0) .gap)
  right := Route.right d.bRule
    (fun i j => l.blockers (.jobB (.ofNat 6 i),1) (.jobB (.ofNat 6 j)))
    (fun i => l.usual (.jobB (.ofNat 6 i),0) .gap)
  clock := l.usual (.clock,0) .gap

def delays (l : Board) : Delays := fun i =>
  let c := Role.crew (.ofNat 3 i)
  {job := l.usual (.gap,0) c
   column := l.usual (.column (.ofNat 3 i),0) c
   force := l.usual (.clock,1) c
   reply := if i=3 then l.usual (.gap,1) .rx else l.usual (c,0) .rx}

def selected (l : Board := ordinary fun _ _ => 0) := (route d l).firstJob d.a d.b
def winner (l : Board := ordinary fun _ _ => 0) := (route d l).assigned d.a d.b d.book
def answer (l : Board := ordinary fun _ _ => 0) := (route d l).answer d.a d.b d.book d.mask
def vacancyTime := first (route d l) d.a d.b
def choose (i : Nat) := pick (delays l i) (column d.book i) (selected d l) (vacancyTime d l)
def receiveTime := reply (delays l) d.book (route d l) d.a d.b

def output : Role → Signal × Signal
  | .jobA j => (announce (route d l).left d.a.testBit j,inhibit (route d l).left d.a.testBit j)
  | .jobB j => (announce (route d l).right d.b.testBit j,inhibit (route d l).right d.b.testBit j)
  | .clock => (strobe 0,mark 549)
  | .gap => (mark (vacancyTime d l+5),mark (vacancyTime d l+37))
  | .column i => (veto (column d.book i),never)
  | .crew i => (mark (choose d l i+5+9*i.val),never)
  | .table => (driven (question d.mask),never)
  | .rx => (never,never)

def expected : Waves := fun (i,k) =>
  if k = 0 then (output d l i).1 else (output d l i).2

variable {g : Lag} {j k n u : Nat}

theorem tableTime : decode (receiveTime d l) = (selected d l,winner d l) ∧
    receiveTime d l ≤ 549 := by
  have hit := Quiet.read (a:=d.a) (b:=d.b) (delays l) d.book (route d l)
  exact ⟨hit.2.1,deadline (delays l) d.book (d:=(route d l).clock) rfl ((route d l).found (a:=d.a) (b:=d.b)).1
    (chosen d.book).1 (chosen d.book).2.1⟩

theorem fresh (i : Fin (n+1)) : Fin.ofNat (n+1) i.val = i := by
  ext
  simp

theorem fromTwo (a b : List Pad) (P : Pad → Prop) :
    (∃ j ∈ a ++ b, P j) ↔ (∃ j ∈ a, P j) ∨ (∃ j ∈ b, P j) := by
  simp only [List.mem_append]
  grind

theorem fromHead (i : Pad) (a : List Pad) (P : Pad → Prop) :
    (∃ j ∈ i :: a, P j) ↔ P i ∨ (∃ j ∈ a, P j) := by
  simp only [List.mem_cons]
  grind

theorem grantTravel :
    travel (pulse j u 0) g.val t ↔ pulse j u g t := by
  simp only [travel,pulse,During,Fin.val_zero]
  omega

theorem raceTravel :
    travel (mark u) g.val t ↔ During t (u+g.val) 4 := by
  unfold travel mark During
  omega

theorem slotTravel : travel (strobe 0) g.val t ↔ strobe g t := by
  simp only [travel,strobe,Fin.val_zero,slot]
  constructor
  · rintro ⟨_,i,b,e⟩
    exact ⟨i,b,by omega⟩
  rintro ⟨i,b,e⟩
  exact ⟨by omega,i,b,by omega⟩

theorem vetoTravel {bit : Nat → Bool} :
    travel (veto bit) g.val t ↔ veto bit (t-g.val) := by
  refine ⟨fun y => y.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨i,_,v,_⟩ := h
  unfold window During at v
  omega

theorem old {g : Nat} {e : Admit.Graph} {r : Route e} {x : Admit.Request} :
    travel (inhibit r x j) g t ↔ ∃ i < 6, e i j ∧ arrives i (pos r x j) g t := by
  simp only [travel,inhibit,arrives,pulse,During,Fin.val_zero]
  grind

theorem enumerate (P : Nat → Prop) :
    (∃ i < n, P i) ↔ ∃ i : Fin n, P i := by
  exact ⟨fun ⟨i,h,b⟩ => ⟨⟨i,h⟩,b⟩,fun ⟨i,b⟩ => ⟨i,i.isLt,b⟩⟩

end Machine

end Pinwheel.Collective.Flow.Quiet
