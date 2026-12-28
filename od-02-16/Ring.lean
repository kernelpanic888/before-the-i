import Scan
namespace OD.Influence

def neighbor (n i : Nat) := if i+1 = n then 0 else i+1
def ring (n : Nat) : Log Nat :=
  (List.range n).flatMap fun i => [⟨i,i,0⟩,⟨neighbor n i,i,1⟩]

theorem ring_proper {Y : Type} (n : Nat) (c : Nat → Y) :
    Proper (ring n) c ↔ ∀ i < n, c i ≠ c (neighbor n i) := by
  constructor
  · intro proper i hi eq
    have hu : (⟨i,i,0⟩ : Row Nat) ∈ ring n :=
      List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩
    have hv : (⟨neighbor n i,i,1⟩ : Row Nat) ∈ ring n :=
      List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩
    exact Nat.zero_ne_one (proper _ hu _ hv eq rfl)
  · intro edges r hr s hs eq same
    simp only [ring,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,
      or_false] at hr hs
    obtain ⟨i,hi,hu⟩ := hr
    obtain ⟨j,_,hv⟩ := hs
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
      change i = j at same <;> subst j
    · rfl
    · exact False.elim (edges i hi eq)
    · exact False.elim (edges i hi eq.symm)
    · rfl

theorem alternating (n : Nat) (c : Nat → Fin 2) (ok : Proper (ring n) c) (j : Nat)
    (hj : j < n) : c j = c 0 ↔ j % 2 = 0 := by
  induction j with
  | zero => simp
  | succ i ih =>
    have step := (ring_proper _ _).mp ok i (by omega)
    rw [neighbor,if_neg (by omega)] at step
    have prev := ih (by omega)
    omega

theorem ring_binary (n : Nat) (hn : 2 ≤ n) : Colours (ring n) 2 ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨c,ok⟩
    have last := (ring_proper _ _).mp ok (n-1) (by omega)
    rw [neighbor,if_pos (by omega)] at last
    have even := alternating _ c ok (n-1) (by omega)
    omega
  · intro even
    refine ⟨fun i => ⟨i%2,by omega⟩,(ring_proper _ _).mpr ?_⟩
    intro i hi eq
    have h : i%2 = (neighbor n i)%2 := congrArg Fin.val eq
    unfold neighbor at h
    split at h <;> omega

theorem ring_three (n : Nat) (hn : 2 ≤ n) : Colours (ring n) 3 := by
  let label := fun i : Nat => if i+1 = n then 2 else i%2
  refine ⟨fun i => ⟨label i,by unfold label; split <;> omega⟩,(ring_proper _ _).mpr ?_⟩
  intro i hi eq
  have h : label i = label (neighbor n i) := congrArg Fin.val eq
  unfold label neighbor at h
  by_cases last : i+1 = n <;> simp only [last, ↓reduceIte] at h <;> split at h <;> omega

theorem ring_least (n : Nat) (hn : 2 ≤ n) : Least (ring n) (2+n%2) := by
  intro k
  constructor
  · intro col
    have two : 2 ≤ k := by
      apply Classical.byContradiction
      intro small
      obtain ⟨c,h⟩ := colours_mono _ (m:=1) (by omega) col
      exact (ring_proper _ _).mp h 0 (by omega) (Subsingleton.elim _ _)
    by_cases h : k = 2
    · subst k
      have even := (ring_binary _ hn).mp col
      omega
    · omega
  · intro le
    by_cases even : n%2 = 0
    · exact colours_mono _ (by omega) ((ring_binary _ hn).mpr even)
    · exact colours_mono _ (by omega) (ring_three _ hn)

end OD.Influence
