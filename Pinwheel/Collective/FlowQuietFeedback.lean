import Pinwheel.Collective.FlowQuietPlan

/-! Check a physical connection against each guard predicate.
Even delayed self-echoes and other dates are present on the wire. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open CellRun
open Return

variable (d : Setup) (l : Board) {t : Nat}

variable (j : Fin 6) (i : Fin 3)

theorem zero : (1 : Fin 2) ≠ 0 := by decide

theorem broadcast {e : Admit.Graph} {r : Route e} {x : Admit.Request} {g : Lag} :
    travel (announce r x j) g.val t ↔ pulse (j.val+1) (pos r x j) g t := grantTravel

theorem grants : wire l (expected d l) .gap 0 t ↔
    offered (route d l).left d.a.testBit t ∨ offered (route d l).right d.b.testBit t := by
  simp only [wire,Board.distance,inputs,connection,↓reduceIte,Option.map_some,Option.getD_some,
    sources,fromTwo,fromGroup,expected,output,true_and,offered,enumerate]
  simp only [broadcast,route,Route.left,Route.right,fresh]

theorem blockA : wire l (expected d l) (.jobA j) 0 t ↔
    busy (route d l).left d.a.testBit j t := by
  by_cases hears : 4 ≤ j.val
  case neg => simp [wire,inputs,connection,hears,busy,route,Route.left]
  simp only [wire,Board.distance,inputs,connection,hears,↓reduceIte,and_self,Option.map_some,
    Option.getD_some,sources,fromGroup,expected,zero,output,old,busy,enumerate]
  simp only [route,Route.left,fresh,decide_eq_true_eq,hears,true_and]
  constructor
  · exact fun ⟨a,_,b⟩ => ⟨a,b⟩
  rintro ⟨a,b,e,s⟩
  exact ⟨a,by simp [Edit.left] at e; simp; omega,b,e,s⟩

theorem blockB : wire l (expected d l) (.jobB j) 0 t ↔
    busy (route d l).right d.b.testBit j t := by
  by_cases hears : 1 ≤ j.val
  case neg => simp [wire,inputs,connection,hears,busy,route,Route.right]
  simp only [wire,Board.distance,inputs,connection,hears,↓reduceIte,and_self,Option.map_some,
    Option.getD_some,sources,fromGroup,expected,zero,output,old,busy,enumerate]
  simp only [route,Route.right,fresh,decide_eq_true_eq,hears,true_and]
  constructor
  · exact fun ⟨a,_,b⟩ => ⟨a,b⟩
  rintro ⟨a,b,e,s⟩
  exact ⟨a,by simp [Edit.right] at e; omega,b,e,s⟩

theorem ticksAt : wire l (expected d l) .gap 1 t ↔ strobe (route d l).clock t := by
  simp only [wire,Board.distance,inputs,connection,↓reduceIte,Option.map_some,Option.getD_some,
    sources,fromHead,List.not_mem_nil,false_and,exists_false,or_false,expected,output,zero,slotTravel]
  rfl

theorem jobAt : wire l (expected d l) (.crew i) 0 t ↔
    During t (asked (delays l i) (vacancyTime d l)) 4 ∨ During t (force (delays l i)) 4 := by
  simp only [wire,Board.distance,inputs,connection,↓reduceIte,Option.map_some,Option.getD_some,
    sources,fromHead,List.not_mem_nil,false_and,exists_false,or_false,expected,output,zero,raceTravel]
  simp only [asked,force,delays,fresh]

theorem vetoAt : wire l (expected d l) (.crew i) 1 t ↔
    veto (column d.book i) (t-(delays l i).column.val) := by
  simp only [wire,Board.distance,inputs,connection,↓reduceIte,Option.map_some,Option.getD_some,
    sources,fromHead,List.not_mem_nil,false_and,exists_false,or_false,expected,output,zero,vetoTravel]
  simp only [delays,fresh]

theorem questionAt (lo : 302 ≤ t) : wire l (expected d l) .rx 1 t ↔
    driven (question d.mask) (t-(l.usual (.table,0) .rx).val) := by
  simp only [wire,Board.distance,inputs,connection,↓reduceIte,Option.map_some,Option.getD_some,
    sources,fromHead,List.not_mem_nil,false_and,exists_false,or_false,expected,output,zero,travel]
  exact and_iff_right (by omega)

theorem raceAt : wire l (expected d l) .rx 0 t ↔
    race (delays l) d.book (selected d l) (vacancyTime d l) t := by
  simp only [wire,Board.distance,inputs,connection,↓reduceIte,Option.map_some,Option.getD_some,
    sources,fromHead,List.not_mem_nil,false_and,exists_false,or_false,expected,output,fromTwo,
    fromGroup,true_and,zero,raceTravel]
  have eq (a : Fin 3) :
      arrived (delays l) d.book (selected d l) (vacancyTime d l) a =
      choose d l a+5+9*a.val+(l.usual (.crew a,0) .rx).val := by
    have ne : a.val ≠ 3 := by omega
    simp only [arrived,choose,delays,ne,↓reduceIte,fresh]
  constructor
  · rintro (⟨a,y⟩|y)
    · exact ⟨a,by omega,by rw [eq]; exact y⟩
    exact ⟨3,by decide,y⟩
  rintro ⟨a,ha,h⟩
  rcases Nat.eq_or_lt_of_le ha with rfl|e
  · exact Or.inr h
  exact Or.inl ⟨⟨a,e⟩,by rw [← eq]; exact h⟩

end Machine

end Pinwheel.Collective.Flow.Quiet
