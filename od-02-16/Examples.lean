import Symbols
import Visible
import Ring

namespace OD.Influence

theorem sixth : firstEvidence (ring 3) 2 = some 6 := by decide

theorem no_amount_of_replays (u : Log Nat) (sub : u ⊆ (ring 3).take 5) :
    ¬ Forced u 2 :=
  repeated_data _ _ _ sub ((canFit_iff _ _).mp (by decide))

theorem triangle : Forced (ring 3) 2 ∧ ∀ a b, ¬ PairForced (ring 3) 2 a b :=
  existence_without_location _ 3 2 (ring_least _ (by decide)) (by decide) (by decide)

theorem triangle_states : Realizable (ring 3) 2 2 ∧ ¬ Realizable (ring 3) 1 2 := by
  have cap := capacity_exact _ 3 2 (by decide) (ring_least 3 (by decide))
  exact ⟨(cap 2).mpr (by decide),fun h => (by decide : ¬ ceilDiv 3 2 ≤ 1) ((cap 1).mp h)⟩

theorem corrupted :
    let t := ring 3 ++ [⟨0,0,1⟩]
    judge t 2 = .inconsistent ∧ firstEvidence t 2 = none := by decide

/- Four symbols, a two-bit response spread over two different questions.
   One unknown symbol is not available for local selection. -/
def square : Log Nat :=
  [⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,1,1⟩,⟨2,0,1⟩,⟨2,1,0⟩,⟨3,0,1⟩,⟨3,1,1⟩]

def omitOne (i : Nat) : Boundary Nat := ⟨fun a => decide (a < 4 ∧ a ≠ i),2,by decide⟩
def alternatives := (List.range 4).map omitOne

theorem unknown_origin : Certain square alternatives ∧
    ¬ ∃ a : Nat, ∀ b ∈ alternatives, b.available a = true := by
  refine ⟨(discover_exact _ _).mp (by decide),?_⟩
  rintro ⟨a,shared⟩
  have ha := shared (omitOne 0) (List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩)
  have bound : a < 4 := (of_decide_eq_true ha : a < 4 ∧ a ≠ 0).1
  have bad := shared (omitOne a) (List.mem_map.mpr ⟨a,List.mem_range.mpr bound,rfl⟩)
  simp [omitOne] at bad

def onlyTwo : Boundary Nat := ⟨fun a => decide (a < 2),2,by decide⟩
theorem lost_certainty : ¬ Certain square (onlyTwo :: alternatives) := by
  rw [← discover_exact]
  decide

end OD.Influence
