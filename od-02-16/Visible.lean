import Boundary

namespace OD.Influence
variable {X W M : Type}

/- A contrast witnessed by two trials already in the log. The exterior
   difference must reach the reader even at fixed private state. -/
def Visible (t : Log X) (g : Mechanism X W M) :=
  ∃ r ∈ t, ∃ s ∈ t, g.inside r.a = g.inside s.a ∧ r.q = s.q ∧ r.y ≠ s.y ∧
    g.outside r.a ≠ g.outside s.a ∧
    g.read (g.outside r.a) (g.inside r.a) r.q ≠ g.read (g.outside s.a) (g.inside r.a) r.q

theorem visible_change (t : Log X) (g : Mechanism X W M) (h : Visible t g) : Change t g := by
  obtain ⟨r,hr,s,hs,_,_,_,ne,_⟩ := h
  exact ⟨r,hr,s,hs,ne⟩

theorem visible_in_every_model (t : Log X) (k : Nat) (no : ¬ Colours t k)
    (g : Mechanism X W (Fin k)) (fit : Fits t (output g)) : Visible t g := by
  apply Classical.byContradiction
  intro hidden
  apply no
  refine ⟨g.inside,?_⟩
  intro r hr s hs eq same
  apply Classical.byContradiction
  intro ne
  have observed : g.read (g.outside r.a) (g.inside r.a) r.q ≠
      g.read (g.outside s.a) (g.inside r.a) r.q := by
    have right := fit s hs
    unfold output at right
    rw [← eq,← same] at right
    exact fun h => ne ((fit r hr).symm.trans (h.trans right))
  exact hidden ⟨r,hr,s,hs,eq,same,ne,fun h => observed (by rw [h]),observed⟩

theorem visible_iff (t : Log X) (k : Nat) : Forced t k ↔ Consistent t ∧
    ∀ (W : Type) (g : Mechanism X W (Fin k)), Fits t (output g) → Visible t g :=
  ⟨fun h => ⟨h.1,fun _ => visible_in_every_model _ _ ((effect_iff _ _).mp h).2⟩,
   fun h => ⟨h.1,fun W g fit => visible_change _ _ (h.2 W g fit)⟩⟩

theorem autonomous_iff [DecidableEq X] [Nonempty X] (t : Log X) (bs : List (Boundary X)) :
    discover t bs = true ↔ Consistent t ∧ bs ≠ [] ∧
    ∀ b ∈ bs, ∀ (W : Type) (g : Mechanism X W (Fin b.budget)),
      Fits t (output g) → Visible (localLog t b) g := by
  rw [discover_exact]
  constructor
  · rintro ⟨ok,ne,all⟩
    refine ⟨ok,ne,?_⟩
    intro b hb W g fit
    exact visible_in_every_model _ _ ((necessary_iff _ ok b).mp (all b hb)) g
      (fun r hr => fit r (List.mem_filter.mp hr).1)
  · rintro ⟨ok,ne,all⟩
    exact ⟨ok,ne,fun b hb W g fit => visible_change _ _ (all b hb W g fit)⟩

end OD.Influence
