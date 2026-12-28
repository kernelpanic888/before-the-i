import Limits
namespace OD.Influence
variable {X : Type} [DecidableEq X] [Nonempty X]

/- Recheck consistency before interpreting a past prefix. -/
def firstEvidence (t : Log X) (k : Nat) : Option Nat :=
  if checkCode t id then
    (List.range (t.length+1)).find? (fun n => decide (judge (t.take n) k = .influence))
  else none

theorem first_exact (t : Log X) (k n : Nat) (pos : 0 < k) :
    firstEvidence t k = some n ↔ Consistent t ∧ n ≤ t.length ∧ Forced (t.take n) k ∧
      ∀ j < n, ¬ Forced (t.take j) k := by
  unfold firstEvidence
  split
  next h =>
    have ok : Consistent t := (check_iff _ _).mp h
    rw [List.find?_eq_some_iff_getElem]
    simp only [List.length_range,List.getElem_range,decide_eq_true_eq,Bool.not_eq_true']
    constructor
    · rintro ⟨hit,i,hi,rfl,earlier⟩
      exact ⟨ok,by omega,(judge_exact _ _ pos).2.2.mp hit,fun j lt force =>
        Bool.eq_false_iff.mp (earlier j lt)
          (decide_eq_true ((judge_exact _ _ pos).2.2.mpr force))⟩
    · rintro ⟨_,le,hit,early⟩
      exact ⟨(judge_exact _ _ pos).2.2.mpr hit,n,by omega,rfl,fun j lt =>
        Bool.eq_false_iff.mpr (fun yes =>
          early j lt ((judge_exact _ _ pos).2.2.mp (of_decide_eq_true yes)))⟩
  next h =>
    have bad : ¬ Consistent t := fun ok => h ((check_iff _ _).mpr ok)
    simp [bad]

omit [DecidableEq X] [Nonempty X] in
theorem repeated_data (t u : Log X) (k : Nat) (sub : u ⊆ t) (fit : Colours t k) :
    ¬ Forced u k := by
  obtain ⟨c,h⟩ := fit
  exact fun force => ((effect_iff _ _).mp force).2
    ⟨c,fun r hr s hs => h r (sub hr) s (sub hs)⟩

end OD.Influence
