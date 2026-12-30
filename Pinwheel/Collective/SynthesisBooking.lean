import Pinwheel.Collective.SynthesisTurns
import Pinwheel.Collective.Booking

/-! Inverse scheduling for the actual Boolean checkpoint alphabet. -/
namespace Pinwheel.Collective.Synthesis

open Booking (width Day)

variable {f w d : Map} {k : Int} {m n : Nat}

/-- Extend one date to the integer cover. -/
def issue (m : Nat) (day : Day) (x : Int) :=
  x + (Booking.enabled day ((x%width m).toNat)).toNat

/-- Read a periodic letter into checkpoint bits. The compiler
and wire use only the first m bits. -/
def bits (d : Map) (i : Nat) := decide ((2*i : Int) < d (2*i))

theorem issue.valid (pos : 0 < width m) (day : Day) : Date (width m) (even (width m)) (issue m day) := by
  constructor
  · intro x; unfold issue; cases Booking.enabled day _ <;> simp <;> omega
  · intro x forced
    rw [even.next] at forced
    have lo := Int.emod_nonneg x (by omega : (width m : Int) ≠ 0)
    have odd : (x%(width m : Int)).toNat % 2 = 1 := by
      unfold permit at forced
      split at forced <;> omega
    simp [issue,Booking.enabled,odd]
  intro x; unfold issue
  rw [Int.add_emod_right]
  omega

theorem issue.nat (m) (day : Day) (j : Nat) : issue m day j = Booking.step m j day := by
  simp [issue,Booking.step,← Int.natCast_emod]

theorem Period.agree {g : Map} (pos : 0 < k) (a : Period k k f) (b : Period k k g)
    (initial : ∀ x, 0 ≤ x → x < k → f x = g x) : f = g := by
  funext j
  obtain ⟨z,lo,hi⟩ := window pos 0 j
  have := initial (j-z*k) (by omega) (by omega)
  rw [a.retreat,b.retreat] at this
  omega

theorem issue.bits (pos : 0 < width m) (letter : Date (width m) (even (width m)) d) :
    issue m (Synthesis.bits d) = d := by
  apply Period.agree (by omega) (valid pos _).turn letter.turn
  intro x lo hi
  unfold issue Booking.enabled
  rw [Int.emod_eq_of_lt lo hi]
  by_cases odd : x.toNat%2 = 1
  · have forced : even (width m) (x+1) = even (width m) x := by
      rw [even.next]
      unfold permit
      rw [Int.emod_eq_of_lt lo hi,if_neg (by omega)]
      omega
    simp [odd,letter.force x forced]
  have val : (2 : Int)*↑(x.toNat/2) = x := by omega
  have := letter.move x
  simp only [Synthesis.bits,val]
  rw [show (x.toNat % 2 == 1) = false by simp [beq_eq_false_iff_ne,odd]]
  by_cases adv : x < d x <;> simp [adv] <;> omega

theorem issue.best (m) (days : List Day) (j : Nat) :
    run (days.map (issue m)) j = Booking.best m days j := by
  induction days generalizing j
  · rfl
  rename_i day ds ih
  rw [List.map_cons,Booking.cons]
  change run (ds.map (issue m)) (issue m day j) = _
  rw [issue.nat,ih]

theorem run.period {ds : List Map} (valid : ∀ d ∈ ds, Date k w d) : Period k k (run ds) := by
  induction ds
  · exact fun _ => rfl
  rename_i d ds ih
  intro j
  change run ds (d (j+k)) = run ds (d j)+k
  rw [(valid d (by simp)).turn,ih (fun g h => valid g (List.mem_cons_of_mem _ h))]

def Programs (m : Nat) (f : Map) (n : Nat) :=
  ∃ days : List Day, days.length = n ∧ ∀ i : Nat, i < width m → (Booking.best m days i : Int) = f i

theorem programIff (pos : 0 < width m) (p : Period (width m) (width m) f) :
    Programs m f n ↔ Realizes (width m) (even (width m)) f n := by
  constructor
  · rintro ⟨ds,rfl,answers⟩
    have issued : ∀ d ∈ ds.map (issue m), Date (width m) (even (width m)) d := by
      intro d member
      obtain ⟨day,_,rfl⟩ := List.mem_map.mp member
      exact issue.valid pos day
    refine ⟨_,List.length_map _,issued,?_⟩
    apply Period.agree (by omega) (run.period issued) p
    intro x lo hi
    have := answers x.toNat (by omega)
    rw [← issue.best,Int.toNat_of_nonneg lo] at this
    exact this
  rintro ⟨ds,rfl,ok,rfl⟩
  refine ⟨ds.map bits,List.length_map _,?_⟩
  intro i _
  rw [← issue.best]
  have same : (ds.map bits).map (issue m) = ds := by
    rw [List.map_map]
    exact List.map_congr_left (g := id) (fun d h => issue.bits pos (ok d h)) |>.trans (List.map_id _)
  rw [same]

theorem lengths (pos : 0 < width m) (l : Lift (width m) f) :
    Programs m f n ↔ Fits f (cuts f) (even (width m)) n := by
  rw [programIff pos l.turn,exactLength ((even.calendar (by omega : 0 < (width m : Int))).model l)]

theorem startBound (size : 2 ≤ width m) :
    (∀ f, Lift (width m) f → ∃ s, Programs m (offset f s 0) n) ↔ width m ≤ n := by
  have same (g : Map) (l : Lift (width m) g) (s : Int) := programIff (m := m) (n := n) (by omega) (l.offsets s 0).turn
  rw [← Int.ofNat_le, ← even.one (by omega : 2 ≤ (width m : Int))]
  apply forall_congr'
  intro g
  apply imp_congr_right
  intro l
  exact exists_congr (same g l)

theorem offsetBound (size : 2 ≤ width m) :
    (∀ f, Lift (width m) f → ∃ s e, Programs m (offset f s e) n) ↔ width m-1 ≤ n := by
  have same (g : Map) (l : Lift (width m) g) (s e : Int) :=
    programIff (m := m) (n := n) (by omega) (l.offsets s e).turn
  rw [show width m-1 ≤ n ↔ (width m : Int)-1 ≤ n by omega,
    ← even.two (by omega : 2 ≤ (width m : Int))]
  apply forall_congr'
  intro g
  apply imp_congr_right
  intro l
  exact exists_congr (fun s => exists_congr (same g l s))

/-- To read f j, divide j−s by k. Launch at the remainder i,
restore the signed quotient z and subtract e. -/
theorem decode {s e z j : Int} {i : Nat} {days : List Day}
    (p : Period (width m) (width m) f)
    (answer : (Booking.best m days i : Int) = offset f s e i)
    (phase : j-s = i+z*(width m : Int)) :
    (Booking.best m days i : Int) + z*(width m : Int) - e = f j := by
  rw [answer,show j = (i+s)+z*(width m : Int) by omega,p.translate]
  unfold offset; omega

end Pinwheel.Collective.Synthesis
