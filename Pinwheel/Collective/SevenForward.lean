import Pinwheel.Collective.SevenRoles

/-! Exact word counts in this family. Every voter uses
stream and HALT. A pulse adds one word. COMMIT supplies the idle
pins. Later observers are charged separately. -/
namespace Pinwheel.Collective.Seven.Forward

variable {f : Plan} {q : Trial} {i j : Participant} {b : Side}

def extra (f : Plan) := (List.finRange 7).filter fun i => decide (f i = .pulse)

def words (f : Plan) := 14 + (extra f).length

def park : Plan := fun _ => .idle

def four : Plan := fun i =>
  if i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 then .pulse else .release

theorem upper :
    (Agreement four ∧ Recovery four) ∧ words four = 18 ∧
    Agreement park ∧ words park = 14 := by
  rw [publish,local_iff]
  unfold Cover
  decide +kernel

theorem two (ok : Agreement f ∧ Recovery f) (b) :
    ∃ i j, bank i = b ∧ bank j = b ∧ i ≠ j ∧ i ∈ extra f ∧ j ∈ extra f := by
  obtain ⟨cover,no⟩ := (publish f).mp ok
  obtain ⟨i,l,_,on⟩ := cover 0 b
  obtain ⟨j,r,ne,also⟩ := cover i b
  have kept (k : Participant) (off : f k ≠ .release) : k ∈ extra f := by
    simp [extra,List.mem_finRange]
    have idle := no k
    cases e : f k <;> simp_all
  exact ⟨i,j,l,r,ne.symm,kept _ on,kept _ also⟩

theorem price (f : Plan) : 14 ≤ words f ∧
    (Agreement f → Recovery f → 18 ≤ words f) := by
  constructor
  · exact Nat.le_add_right _ _
  intro vote forward
  obtain ⟨a,b,la,lb,ab,ha,hb⟩ := two ⟨vote,forward⟩ false
  obtain ⟨c,d,rc,rd,cd,hc,hd⟩ := two ⟨vote,forward⟩ true
  have nd : [a,b,c,d].Nodup := by simp; grind
  have sub : [a,b,c,d] ⊆ extra f := by simp [List.cons_subset,ha,hb,hc,hd]
  exact Nat.add_le_add_left (nd.length_le_of_subset sub) 14

end Pinwheel.Collective.Seven.Forward
