import Std

/-! Timing law for a counter followed by a one-bit reader. The input is a
history of raw samples on a common clock. The first component is the
counter event. The second is the independent bit available to the reader.
Samples beyond the finite history are (true, false), the idle state. -/
namespace Pinwheel.Collective.Selection

abbrev Wave := List (Bool × Bool)

def seek (wave : Wave) : Wave := wave.dropWhile (fun p => !p.1)

/-- Index zero stands for START count one. The counter accepts the first
available event. Following a nonfinal acceptance, it skips stride raw
samples including the accepted one. The reader samples lag clocks after
the final acceptance. -/
def read (lag stride : Nat) : Nat → Wave → Bool
  | 0, wave => ((seek wave)[lag]?.getD (true, false)).2
  | k + 1, wave => read lag stride k ((seek wave).drop stride)

def Quiet (wave : Wave) : Prop := ∀ p ∈ wave, p.1 = false

structure Slot where
  mark : Bool
  label : Bool
  width : Nat
  gap : Wave

def Slot.wave (s : Slot) : Wave := List.replicate s.width (s.mark, s.label) ++ s.gap

def Slot.Valid (lag stride : Nat) (s : Slot) : Prop :=
  Quiet s.gap ∧ (s.mark = true →
    lag < s.width ∧ s.width ≤ stride ∧ stride ≤ s.width + s.gap.length)

def labels (xs : List Slot) : List Bool :=
  xs.filterMap fun s => if s.mark then some s.label else none

variable {lag stride : Nat} {gap : Wave} {s : Slot}

theorem quiet (k : Nat) (wave : Wave) (q : Quiet gap) :
    read lag stride k (gap ++ wave) = read lag stride k wave := by
  have cut : seek (gap ++ wave) = seek wave := by
    apply List.dropWhile_append_of_pos
    exact fun p hp => by simp [q p hp]
  cases k
  all_goals simp only [read, cut]

private theorem miss (k : Nat) (wave : Wave) (v : s.Valid lag stride) (m : s.mark = false) :
    read lag stride k (s.wave ++ wave) = read lag stride k wave := by
  apply quiet
  intro p hp
  rcases List.mem_append.mp hp with hr | hg
  · rw [(List.mem_replicate.mp hr).2]
    exact m
  · exact v.1 p hg

private theorem starts (wave : Wave) (v : s.Valid lag stride) (m : s.mark = true) :
    seek (s.wave ++ wave) = s.wave ++ wave := by
  have pos := (v.2 m).1
  simp only [Slot.wave]
  cases w : s.width
  · omega
  · simp [List.replicate_succ, seek, m]

private theorem hit (wave : Wave) (v : s.Valid lag stride) (m : s.mark = true) :
    read lag stride 0 (s.wave ++ wave) = s.label := by
  rw [read, starts wave v m, Slot.wave, List.append_assoc]
  rw [List.getElem?_append_left (by simpa using (v.2 m).1)]
  simp [(v.2 m).1]

private theorem advance (k : Nat) (wave : Wave) (v : s.Valid lag stride) (m : s.mark = true) :
    read lag stride (k + 1) (s.wave ++ wave) = read lag stride k wave := by
  obtain ⟨_, skip, room⟩ := v.2 m
  rw [read, starts wave v m, List.drop_append_of_le_length (by simpa [Slot.wave] using room)]
  apply quiet
  simp only [Slot.wave, List.drop_append, List.drop_replicate, Nat.sub_eq_zero_of_le skip,
    List.replicate_zero, List.nil_append, List.length_replicate]
  exact fun p hp => v.1 p (List.mem_of_mem_drop hp)

/-- For any finite number of slots, return the label on the requested
marked position, or zero if there are too few. Data can change freely
during quiet gaps, including arbitrarily long host stalls. -/
theorem selection (k : Nat) (slots : List Slot) (valid : ∀ s ∈ slots, s.Valid lag stride) :
    read lag stride k (slots.flatMap Slot.wave) = (labels slots)[k]?.getD false := by
  induction slots generalizing k
  · induction k
    all_goals simp_all [labels, read, seek]
  rename_i s xs ih
  have v := valid s (by simp)
  have rest := fun k => ih k (fun z hz => valid z (List.mem_cons_of_mem _ hz))
  simp only [List.flatMap_cons]
  cases m : s.mark
  · rw [miss k _ v m]
    simpa [labels, m] using rest k
  cases k
  · simp [labels, m, hit _ v m]
  rename_i j
  rw [advance j _ v m]
  simpa [labels, m] using rest j

theorem threshold (k : Nat) (slots : List Slot) (valid : ∀ s ∈ slots, s.Valid lag stride)
    (ready : ∀ s ∈ slots, s.mark = true → s.label = true) :
    read lag stride k (slots.flatMap Slot.wave) = true ↔ k < (labels slots).length := by
  rw [selection _ _ valid]
  by_cases inRange : k < (labels slots).length
  · have mem := List.getElem_mem inRange
    obtain ⟨s, hs, h⟩ := List.mem_filterMap.mp mem
    split at h
    · rename_i m
      simp [ready s hs m] at h
      simp [h.symm, inRange]
    · contradiction
  · simp [inRange]

/-- One representative waveform for indexing. The general selection
theorem permits arbitrary data on quiet cycles and longer gaps. -/
def dataSlot (b : Bool) : Slot := ⟨true, b, 7, [(false, false), (false, b)]⟩

theorem index (k : Nat) (data : List Bool) :
    read 5 8 k ((data.map dataSlot).flatMap Slot.wave) = data[k]?.getD false := by
  rw [selection]
  · suffices labels (data.map dataSlot) = data by rw [this]
    induction data
    all_goals simp_all [labels, dataSlot]
  intro z hz
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
  simp [Slot.Valid, dataSlot, Quiet]

/-- Bob materializes one entire column from his private input. Alice
chooses the row independently. The physical loader also needs n ≤ 65535. -/
theorem table {n : Nat} {β : Type} (f : Fin n → β → Bool) (row : Fin n) (column : β) :
    read 5 8 row.val (((List.ofFn (fun i => f i column)).map dataSlot).flatMap Slot.wave) =
      f row column := by
  rw [index]
  simp

end Pinwheel.Collective.Selection
