import Pinwheel.Collective.FlowMetersSilent

/-! The unnamed union of private completion times can certify exclusive service. -/
namespace Pinwheel.Collective.Flow.Bank

open Duplex
open Cover (yesA yesB exclusive)

variable {ι α : Type} {g : List ι} {p q : States ι} {i : ι}
    {s t : Phase} {a b : Pair} {w v : List Pair}
open Counters (cold Test alone yes_a yes_b alone_cons log remember visit hearsA hearsB)
variable [DecidableEq ι] {j : ι} {r : List ι} {x y n : Nat} {d : List Nat}

def price (r : List ι) (w : List Pair) (i : ι) :=
  Cover.cost i .live (log (remember r) w)
def dates (g r : List ι) (w : List Pair) := g.map (price r w)
def Filled (n : Nat) (d : List Nat) := ∀ m ≤ n, m ∈ d

theorem atMost : price r w i ≤ r.length := by
  have e := (Counters.bound (i:=i) (s:=.live) (x:=log (remember r) w)).1
  exact Nat.le_trans e (by simp [log,Counters.length,Nat.min_le_left])

theorem headPrice (e : w.length = r.length) :
    price (j::r) (a::w) i =
      if off (Counters.change cold (visit j r) a i) then r.length+1 else price r w i := by
  split
  · exact (Counters.immediate (p:=cold) (l:=remember r) (by rw [Counters.length,e])).mp ‹_› |>.trans (by rw [Counters.length])
  rename_i n
  have f : Counters.change cold (visit j r) a i = .live := by
    cases y : Counters.change cold (visit j r) a i <;> first | rfl | exact False.elim (n (by rw [y];rfl))
  unfold price; rw [remember,Counters.records,Cover.price]
  change (off (Counters.change cold (visit j r) a i)).toNat + Cover.cost i (Counters.change cold (visit j r) a i) _ = _
  rw [f]; exact Nat.zero_add _

theorem outside (e : w.length = r.length) (u : i ∉ j::r) :
    price (j::r) (a::w) i = if a.left then r.length+1 else price r w i := by
  rw [headPrice e,hearsA u (show cold i = .live from rfl)]

theorem inside (e : w.length = r.length) :
    price (j::r) (a::w) j = if a.right then r.length+1 else price r w j := by
  rw [headPrice e,hearsB (show cold j = .live from rfl)]

theorem others (e : w.length = r.length) (m : j ∉ r) :
    dates r (j::r) (a::w) = dates r r w := by
  apply List.map_congr_left
  intro i h
  rw [headPrice e,Counters.unchanged h m (show cold i = .live from rfl)]
  rfl

theorem Filled.succ :
    Filled (n+1) ((n+1)::d) ↔ Filled n d := by
  constructor
  · intro h m b
    exact (List.mem_cons.mp (h m (by omega))).resolve_left (by omega)
  intro h m b
  rcases Nat.eq_or_lt_of_le b with t|t
  · exact List.mem_cons.mpr (Or.inl t)
  exact List.mem_cons_of_mem _ (h _ (by omega))

theorem Filled.swap :
    Filled n (x::y::d) ↔ Filled n (y::x::d) := by
  simp only [Filled,List.mem_cons]
  grind

theorem duplicate (e : d.length = n) :
    ¬Filled (n+1) ((n+1)::(n+1)::d) := by
  rw [Filled.succ]
  intro h
  have p : List.range (n+1) ⊆ d := by
    intro i m
    have b := List.mem_range.mp m
    exact (List.mem_cons.mp (h i (by omega))).resolve_left (by omega)
  have b := List.nodup_range.length_le_of_subset p
  rw [List.length_range,e] at b
  omega

theorem miss (u : i ∉ j::r) (e : w.length = r.length) (m : j ∉ r) :
    ¬Filled (r.length+1) (dates (i::j::r) (j::r) (empty::w)) := by
  intro h
  have y := h (r.length+1) (Nat.le_refl _)
  change r.length+1 ∈ price (j::r) _ i :: price (j::r) _ j :: dates r (j::r) _ at y
  rw [outside e u,inside e,others e m] at y
  simp [empty,dates] at y
  rcases y with h|h|⟨k,t,h⟩ <;> have b := atMost (i:=i) (w:=w) (r:=r)
  · omega
  · have x := atMost (i:=j) (w:=w) (r:=r); omega
  have x := atMost (i:=k) (w:=w) (r:=r); omega

theorem exactDates (o : (i::r).Nodup) (e : w.length = r.length) :
    Filled r.length (dates (i::r) r w) ↔ alone w := by
  induction r generalizing i w
  · have h : w = [] := by simpa using e
    simp [h,Filled,dates,price,log,remember,Cover.cost,Cover.taps,Tap.bill,alone]
  rename_i j r ih
  cases w
  · contradiction
  rename_i a w
  obtain ⟨u,t⟩ := List.nodup_cons.mp o
  obtain ⟨m,n⟩ := List.nodup_cons.mp t
  have f := Nat.succ.inj e
  rw [alone_cons,List.length_cons]
  change Filled _ (price (j::r) (a::w) i :: price (j::r) (a::w) j :: dates r (j::r) (a::w)) ↔ _
  rw [outside f u,inside f,others f m]
  rcases a with ⟨x,y⟩
  cases x <;> cases y
  · have z := miss u f m
    change ¬Filled _ (price (j::r) (empty::w) i :: price (j::r) (empty::w) j :: dates r (j::r) (empty::w)) at z
    rw [outside f u,inside f,others f m] at z
    simpa [exclusive,empty] using z
  · rw [Filled.swap]
    simpa [exclusive,dates,Filled.succ] using ih (i:=i) (List.nodup_cons.mpr ⟨fun m => u (List.mem_cons_of_mem _ m),n⟩) f
  · simpa [exclusive,dates,Filled.succ] using ih t f
  simpa [exclusive] using duplicate (d:=dates r r w) (n:=r.length) (by simp [dates])

end Pinwheel.Collective.Flow.Bank
