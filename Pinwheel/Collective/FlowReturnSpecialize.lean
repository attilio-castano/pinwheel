import Pinwheel.Collective.FlowReturnEdit

/-! Either continuation consumes the vacancy without a host read. -/
namespace Pinwheel.Collective.Flow.Return

namespace Edit
open Duplex Line Program.StreamingReady Pipeline

variable {a b mask d : Nat} {table : List Nat} {taps : Nat → Nat → Bool}
  {hub screen : Inhibit.Board d Nat} {ph pm pr : Program}
  {h : Execution d ph} {meter : Execution d pm} {rx : Execution d pr}
  {delay : Nat → Nat}

/-- Look up eligibility on the wires. The questioner needs only its own mask. -/
theorem directory (seven : table.length = 7)
    (jobIn : Offers taps 7 (vacant a b))
    (fixed : Installed hub Six.crews taps 513 (book 4 Six.crews (table.map Six.names)))
    (finish : Emits hub Six.crews 513 11)
    (wire : ∀ i ∈ Six.crews, delay i ≤ 8) (second : Adapter true h 810)
    (pins : Link h Six.crews (Signal.track hub) delay (fun _ => 0) 812 48)
    (quiet : ∀ i ≥ 812, (h.input i).command ≠ 3) :
    Offers (overlay h 810 1) 4 (ask (vacant a b) Six.crews (table.map Six.names)) := by
  have length : (book 4 Six.crews (table.map Six.names)).length = 11 := by
    simp [book,seven,Six.crews]
  refine Offers.thenAsk (n:=4) (δ:=1) ?_ (by decide) Search.fallback fixed ?_ wire second
    (fun _ => Nat.le_refl 0) (by decide) ?_ pins quiet
  · simpa [seven] using jobIn
  · rwa [length]
  rw [opening,length,List.length_map,seven]
  decide +kernel

theorem membership {P : Nat → Prop} {n i t : Nat} {values : List Bool} {v : Bool}
    (size : values.length = n) (target : Least P i) (row : values[i]? = some v)
    (incoming : Offers taps n P)
    (fixed : Installed screen [0] taps t (panel values))
    (measure : Reader screen [0] meter taps bothAt t (panel values))
    (clear : Clear screen [0] (stop t n) n) (still : Still screen [0] (stop t n) n)
    (q : Policy meter rx t n (fun m => m=1)) :
    Cadence.Sample rx (t+1) (stamp t n v.toNat) (v = true) := by
  subst n
  obtain ⟨k,found,x,result,sample⟩ := Offers.test (xs:=values) incoming fixed measure clear still q
  rw [found.unique target,row] at result
  rw [Option.some.inj result]
  exact sample

theorem readCrew (seven : table.length = 7)
    (incoming : Offers taps 4 (ask (vacant a b) Six.crews (table.map Six.names)))
    (fixed : Installed screen [0] taps 812 (panel (Search.panelAt mask)))
    (measure : Reader screen [0] meter taps bothAt 812 (panel (Search.panelAt mask)))
    (clear : Clear screen [0] 872 4) (still : Still screen [0] 872 4)
    (q : Policy meter rx 812 4 (fun m => m=1)) :
    let v := answer a b table mask
    Cadence.Sample rx 813 (878+v.toNat*4) (v = true) := by
  obtain ⟨h,pick⟩ := forwards (a:=a) (b:=b) seven
  exact membership (values:=Search.panelAt mask) rfl pick (Search.panel_value _ h) incoming fixed
    measure clear still q

/-- Same answer 263 ticks earlier at the terminal edge. The reader must now
know the table as well as the mask in advance. -/
theorem readJob (seven : table.length = 7) (incoming : Offers taps 7 (vacant a b))
    (fixed : Installed screen [0] taps 513 (panel (direct table mask)))
    (measure : Reader screen [0] meter taps bothAt 513 (panel (direct table mask)))
    (clear : Clear screen [0] 609 7) (still : Still screen [0] 609 7)
    (q : Policy meter rx 513 7 (fun m => m=1)) :
    let v := answer a b table mask
    Cadence.Sample rx 514 (615+v.toNat*4) (v = true) := by
  have bound : firstJob a b < table.length := seven.symm ▸ Nat.lt_succ_of_le found.1
  exact membership (values:=direct table mask) (by simp [direct,seven]) found.2
    (precompute bound) incoming fixed measure clear still q

end Edit

end Pinwheel.Collective.Flow.Return
