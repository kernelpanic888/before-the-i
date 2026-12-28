import Scan

namespace OD.Influence
variable {X : Type}

/- A candidate boundary says which variants can be initiated locally
   under matched conditions. Its budget covers every residual private
   path to the readout, including any selection or sensing apparatus. -/
structure Boundary (X : Type) where
  available : X → Bool
  budget : Nat
  pos : 0 < budget

def localLog (t : Log X) (b : Boundary X) := t.filter (fun r => b.available r.a)
def Necessary (t : Log X) (b : Boundary X) :=
  ∀ (W : Type) (g : Mechanism X W (Fin b.budget)), Fits t (output g) → Change (localLog t b) g

/-- An explanation on the accessible part extends to the entire log.
    Uncontrolled variants may use separate exterior states. -/
theorem extend_echo (t : Log X) (ok : Consistent t) (b : Boundary X)
    (col : Colours (localLog t b) b.budget) :
    ∃ g : Mechanism X (Option X) (Fin b.budget), Fits t (output g) ∧
      ∀ a, b.available a = true → g.outside a = none := by
  obtain ⟨z,h⟩ := col
  obtain ⟨read,hr⟩ := (realization _ _).mp h
  obtain ⟨f,hf⟩ := (consistency_iff t).mp ok
  let w := fun a => if b.available a then none else some a
  let g : Mechanism X (Option X) (Fin b.budget) :=
    ⟨w,z,fun ext m => match ext with | none => read m | some a => f a⟩
  refine ⟨g,?_,fun a ha => by simp [g,w,ha]⟩
  intro r hrt
  cases e : b.available r.a with
  | false => simpa [output,g,w,e] using hf r hrt
  | true => simpa [output,g,w,e] using hr r (List.mem_filter.mpr ⟨hrt,e⟩)

theorem necessary_iff (t : Log X) (ok : Consistent t) (b : Boundary X) :
    Necessary t b ↔ ¬ Colours (localLog t b) b.budget := by
  constructor
  · intro need col
    obtain ⟨g,fit,h⟩ := extend_echo _ ok b col
    obtain ⟨r,hr,s,hs,ne⟩ := need _ g fit
    exact ne ((h _ (List.mem_filter.mp hr).2).trans (h _ (List.mem_filter.mp hs).2).symm)
  · intro no W g fit
    have sub : localLog t b ⊆ t := fun _ h => (List.mem_filter.mp h).1
    have valid : Consistent (localLog t b) := fun r hr s hs => ok r (sub hr) s (sub hs)
    exact ((effect_iff _ _).mpr ⟨valid,no⟩).2 W g (fun r hr => fit r (sub hr))

/-- The actual boundary is unknown. A blank candidate list never counts. -/
def Certain (t : Log X) (bs : List (Boundary X)) :=
  Consistent t ∧ bs ≠ [] ∧ ∀ b ∈ bs, Necessary t b

def discover [DecidableEq X] (t : Log X) (bs : List (Boundary X)) :=
  checkCode t id && !bs.isEmpty && bs.all (fun b => !canFit (localLog t b) b.budget)

theorem discover_exact [DecidableEq X] [Nonempty X] (t : Log X) (bs : List (Boundary X)) :
    discover t bs = true ↔ Certain t bs := by
  simp only [discover,Bool.and_eq_true,check_iff,Bool.not_eq_true',List.all_eq_true,
    List.isEmpty_eq_false_iff]
  simp only [Bool.eq_false_iff, Ne, canFit_iff]
  constructor
  · rintro ⟨⟨ok,ne⟩,h⟩
    exact ⟨ok,ne,fun b hb => (necessary_iff _ ok b).mpr (h b hb)⟩
  · rintro ⟨ok,ne,h⟩
    exact ⟨⟨ok,ne⟩,fun b hb => (necessary_iff _ ok b).mp (h b hb)⟩

theorem silent_boundary (t : Log X) (bs : List (Boundary X)) (b : Boundary X)
    (hb : b ∈ bs) (idle : ∀ a, b.available a = false) : ¬ Certain t bs := by
  rintro ⟨ok,_,all⟩
  apply (necessary_iff _ ok _).mp (all b hb)
  refine ⟨fun _ => ⟨0,b.pos⟩,?_⟩
  simp [Proper,localLog,idle]

end OD.Influence
