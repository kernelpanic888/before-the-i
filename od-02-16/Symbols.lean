import Boundary

namespace OD.Influence
variable {X Y : Type}

/- The three codebooks can be changed independently. No cross-column
   identity, ordering, metric or semantic dictionary is used. -/
def renameLog (t : Log X) (p q y : X → Y) : Log Y :=
  t.map fun r => ⟨p r.a, q r.q, y r.y⟩

theorem rename_colours (t : Log X) (p q y : X → Y) (back : Y → X)
    (inv : ∀ a, back (p a) = a) (hq : Function.Injective q) (hy : Function.Injective y)
    (k : Nat) : Colours (renameLog t p q y) k ↔ Colours t k := by
  constructor
  · rintro ⟨c,h⟩
    refine ⟨fun a => c (p a),?_⟩
    intro r hr s hs eq same
    exact hy (h _ (List.mem_map.mpr ⟨r,hr,rfl⟩) _ (List.mem_map.mpr ⟨s,hs,rfl⟩)
      eq (congrArg q same))
  · rintro ⟨c,h⟩
    refine ⟨fun a => c (back a),?_⟩
    intro r hr s hs eq same
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
    change c (back (p u.a)) = c (back (p v.a)) at eq
    rw [inv, inv] at eq
    exact congrArg y (h _ hu _ hv eq (hq same))

theorem rename_minimum [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (t : Log X) (p q y : X → Y) (back : Y → X)
    (inv : ∀ a, back (p a) = a) (hq : Function.Injective q) (hy : Function.Injective y)
    (r : Nat) : minimum (renameLog t p q y) = some r ↔ minimum t = some r := by
  simp only [minimum_exact,Least,rename_colours t p q y back inv hq hy]

theorem unrestricted_budget [DecidableEq X] (t : Log X) (ok : Consistent t) :
    ∃ k : Nat, 0 < k ∧ ∃ g : Mechanism X Unit (Fin k), Fits t (output g) :=
  ⟨(names t).length+1,Nat.succ_pos _,(internal_only _ _).mp (upper t ok)⟩

end OD.Influence
