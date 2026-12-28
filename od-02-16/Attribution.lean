import Search
namespace OD.Influence
variable {X : Type}

/- One question actually asked in both conditions must separate them. -/
def Clash (t : Log X) (a b : X) :=
  ∃ r ∈ t, ∃ s ∈ t, r.a = a ∧ s.a = b ∧ r.q = s.q ∧ r.y ≠ s.y

def PairForced (t : Log X) (k : Nat) (a b : X) :=
  ∀ (W : Type) (g : Mechanism X W (Fin k)), Fits t (output g) → g.outside a ≠ g.outside b

theorem clash_symm (t : Log X) (a b : X) (h : Clash t a b) : Clash t b a := by
  obtain ⟨r,hr,s,hs,ra,sb,eq,ne⟩ := h
  exact ⟨s,hs,r,hr,sb,ra,eq.symm,Ne.symm ne⟩

theorem same_inside (t : Log X) (g : Mechanism X W M) (fit : Fits t (output g))
    (a b : X) (same : g.inside a = g.inside b) (test : Clash t a b) :
    g.outside a ≠ g.outside b := by
  obtain ⟨r,hr,s,hs,rfl,rfl,eq,ne⟩ := test
  intro world
  exact ne (joint_code _ _ fit r hr s hs (Prod.ext world same) eq)

theorem no_clash_model (t : Log X) (ok : Consistent t) (k : Nat) (pos : 0 < k)
    (a b : X) (no : ¬ Clash t a b) :
    ∃ g : Mechanism X X (Fin k), Fits t (output g) ∧ g.outside a = g.outside b := by
  classical
  let c := fun x => if x = b then a else x
  have good : Proper t c := by
    intro r hr s hs eq same
    have direct : r.a = s.a → r.y = s.y := fun h => ok r hr s hs h same
    have forward : r.a = a → s.a = b → r.y = s.y :=
      fun ha hb => Classical.byContradiction fun ne => no ⟨r,hr,s,hs,ha,hb,same,ne⟩
    have back : r.a = b → s.a = a → r.y = s.y :=
      fun hb ha => Classical.byContradiction fun ne => no ⟨s,hs,r,hr,ha,hb,same.symm,Ne.symm ne⟩
    unfold c at eq
    split at eq <;> split at eq <;> grind
  obtain ⟨read,fit⟩ := (realization _ _).mp good
  refine ⟨⟨c,fun _ => ⟨0,pos⟩,fun w _ => read w⟩,fit,?_⟩
  change c a = c b
  simp [c]

/- One spare bit can account for any ONE preselected comparison, even
   if it cannot account for the whole experiment. The world stores the
   variant, except that b shares a's external state. -/
theorem one_bit_hides_pair (t : Log X) (ok : Consistent t) (k : Nat) (two : 2 ≤ k)
    (a b : X) :
    ∃ g : Mechanism X X (Fin k), Fits t (output g) ∧ g.outside a = g.outside b := by
  classical
  obtain ⟨f,fit⟩ := (consistency_iff t).mp ok
  let w := fun x => if x = b then a else x
  let z := fun x => if x = b then (⟨1,by omega⟩ : Fin k) else ⟨0,by omega⟩
  let g : Mechanism X X (Fin k) := ⟨w,z,fun r i => if i.val = 1 then f b else f r⟩
  refine ⟨g,?_,by simp [g,w]⟩
  intro r hr
  have eq : output g r.a r.q = f r.a r.q := by
    by_cases h : r.a = b <;> simp [output,g,w,z,h]
  exact eq.trans (fit _ hr)

theorem pair_criterion (t : Log X) (ok : Consistent t) (k : Nat) (pos : 0 < k)
    (a b : X) : PairForced t k a b ↔ k = 1 ∧ Clash t a b := by
  constructor
  · intro need
    constructor
    · by_cases two : 2 ≤ k
      · obtain ⟨g,fit,eq⟩ := one_bit_hides_pair _ ok k two a b
        exact False.elim (need _ g fit eq)
      · omega
    · apply Classical.byContradiction
      intro no
      obtain ⟨g,fit,eq⟩ := no_clash_model _ ok k pos a b no
      exact need _ g fit eq
  · rintro ⟨rfl,clash⟩ W g fit
    exact same_inside t g fit a b (Subsingleton.elim _ _) clash

theorem contrast_to_idle (t : Log X) (k : Nat) (force : Forced t k) (idle : X)
    (g : Mechanism X W (Fin k)) (fit : Fits t (output g)) :
    ∃ r ∈ t, g.outside r.a ≠ g.outside idle := by
  obtain ⟨r,hr,s,hs,ne⟩ := force.2 _ g fit
  by_cases same : g.outside r.a = g.outside idle
  · exact ⟨s,hs,fun h => ne (same.trans h.symm)⟩
  · exact ⟨r,hr,same⟩

theorem existence_without_location (t : Log X) (r k : Nat) (min : Least t r)
    (two : 2 ≤ k) (small : k < r) :
    Forced t k ∧ ∀ a b, ¬ PairForced t k a b := by
  have force := (threshold _ _ min k).mpr small
  exact ⟨force,fun a b h => by
    have one := ((pair_criterion _ force.1 k (by omega) a b).mp h).1
    omega⟩

end OD.Influence
