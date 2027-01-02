import Pinwheel.Collective.RoundsMove

/-! Within a batch the parties can be different and each bit may inspect a whole private row. -/
namespace Pinwheel.Collective.Rounds

variable {m q n r t i j k v b : Nat}
variable {c d e : Box} {a : Offers} {u x y : Row}

abbrev Poll (b : Nat) := Fin b → Nat → Row → Prop

def observe (q : Nat) (ask : Poll b) (a : Offers) (s : Fin b) :=
  ∃ i, i < q ∧ ask s i (a i)

def on (q : Nat) (ask : Poll b) (c : Box) (s : Fin b) :=
  ∃ i, i < q ∧ i ∉ c.free ∧ ask s i (c.bids i)

def Safe (q : Nat) (ask : Poll b) (c : Box) (pending : List (Fin b)) :=
  ∀ s, s ∉ pending → on q ask c s

def May (m r : Nat) (ask : Poll b) (c : Box) (pending : List (Fin b)) :=
  ∃ s ∈ pending, ∃ i ∈ c.free, ∃ u, Single m (c.cap r) u ∧ ask s i u

variable {ask : Poll b} {pending : List (Fin b)} {s : Fin b}

theorem Safe.erase (safe : Safe q ask c pending) (ok : Valid m q n (r+1) c)
    (free : i ∈ c.free) (high : ask s i u) :
    Safe q ask (c.lock i u x y) (pending.erase s) := by
  intro k absent
  by_cases eq : k=s
  · subst k
    exact ⟨i,ok.limit _ free,(taken ok).1,by rw [(taken ok).2]; exact high⟩
  obtain ⟨p,hp,old,loud⟩ := safe k (fun h => absent ((List.mem_erase_of_ne eq).mpr h))
  exact ⟨p,hp,(kept old free).1,by rw [(kept old free).2]; exact loud⟩

theorem Safe.fixed (safe : Safe q ask c pending) (off : ¬ May m r ask c pending)
    (inside : c.fits m q r a) : observe q ask a = on q ask c := by
  funext s
  apply propext
  constructor
  · rintro ⟨i,hi,yes⟩
    by_cases old : i ∉ c.free
    · exact ⟨i,hi,old,by rwa [← (inside i hi).2 old]⟩
    apply safe s
    intro mem
    have free := Classical.byContradiction old
    exact off ⟨s,mem,i,free,a i,(inside i hi).1 free,yes⟩
  rintro ⟨i,hi,old,yes⟩
  exact ⟨i,hi,by rw [(inside i hi).2 old]; exact yes⟩

def Keep (m q n r : Nat) (ask : Poll b) (k : Nat) (c d : Box) :=
  Valid m q n r d ∧ c.free.length ≤ d.free.length+k ∧
  mass m c.price ≤ mass m d.price+k ∧
  ∀ a, d.fits m q r a → c.fits m q (r+1) a ∧ observe q ask a = on q ask d

theorem saturated (safe : Safe q ask c pending) (ok : Valid m q n (r+1) c)
    (off : ¬ May m r ask c pending) (k : Nat) : Keep m q n r ask k c c := by
  exact ⟨ok.lower,Nat.le_add_right _ _,Nat.le_add_right _ _,
    fun _ inside => ⟨lower inside,safe.fixed off inside⟩⟩

theorem reserve (safe : Safe q ask c pending) (ok : Valid m q n (r+1) c)
    (room : pending.length ≤ k) : ∃ d, Keep m q n r ask k c d := by
  induction k generalizing c pending
  · have gone := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero room)
    exact ⟨c,saturated safe ok (by simp [May,gone]) _⟩
  rename_i k ih
  by_cases openBit : May m r ask c pending
  · obtain ⟨s,hs,i,free,u,one,high⟩ := openBit
    obtain ⟨x,y,move⟩ := moving one
    have tail := safe.erase (x := x) (y := y) ok free high
    obtain ⟨d,hd,used,paid,stay⟩ := ih tail (ok.lock free move) (by rw [List.length_erase_of_mem hs]; omega)
    refine ⟨d,hd,?_,?_,fun a here => ⟨back ok free move one (stay a here).1,(stay a here).2⟩⟩
    · change (c.free.erase i).length ≤ _ at used
      rw [List.length_erase_of_mem free] at used
      omega
    change mass m y ≤ _ at paid
    have := move.pay
    omega
  exact ⟨c,saturated safe ok openBit _⟩

theorem resolve (ok : Valid m q n (r+1) c) (ask : Poll b) :
    ∃ d, Keep m q n r ask b c d := by
  exact reserve (pending := List.finRange b) (fun s h => False.elim (h (List.mem_finRange s)))
    ok (Nat.le_of_eq List.length_finRange)

end Pinwheel.Collective.Rounds
