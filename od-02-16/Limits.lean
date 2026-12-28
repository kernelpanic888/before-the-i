import Attribution

namespace OD.Influence
variable {X : Type}

/- A passive schedule can produce arbitrary pairings. A common cause
   can supply both a local mark and the external event without any
   causal arrow from the former to the latter. -/
def signal (coupled : Bool) (source background : X) :=
  if coupled then source else background

def natural (coupled : Bool) (e : Nat → X) (i : Nat) :=
  (e i, signal coupled (e i) (e i))

def Depends (f : X → X → X) := ∃ a b e, f a e ≠ f b e

theorem natural_same (e : Nat → X) : natural true e = natural false e := rfl

theorem causality_differs (a b : X) (ne : a ≠ b) :
    Depends (signal true : X → X → X) ∧ ¬ Depends (signal false : X → X → X) := by
  refine ⟨⟨a,b,a,ne⟩,?_⟩
  rintro ⟨_,_,_,diff⟩
  exact diff rfl

theorem passive_limit (a b : X) (ne : a ≠ b) (e : Nat → X) :
    ¬ ∃ d : (Nat → X × X) → Bool, ∀ c : Bool,
      d (natural c e) = true ↔ Depends (signal c : X → X → X) := by
  rintro ⟨d,h⟩
  obtain ⟨yes,no⟩ := causality_differs a b ne
  exact no ((h false).mp ((h true).mpr yes))

/- An active protocol can still receive exactly the same reply function
   from a changing exterior and a private echo. -/
def outward (base : X) (f : X → X → X) : Mechanism X X X :=
  ⟨id,fun _ => base,fun w _ => f w⟩

def echo (base : X) (f : X → X → X) : Mechanism X X X :=
  ⟨fun _ => base,id,fun _ z => f z⟩

theorem identical_interfaces (base : X) (f : X → X → X) :
    output (outward base f) = output (echo base f) := rfl

theorem active_limit (base : X) (t : Log X) (ok : Consistent t) (r s : Row X)
    (hr : r ∈ t) (hs : s ∈ t) (ne : r.a ≠ s.a) :
    ¬ ∃ d : (X → X → X) → Bool, ∀ g : Mechanism X X X,
      Fits t (output g) → (d (output g) = true ↔ Change t g) := by
  obtain ⟨f,fit⟩ := (consistency_iff t).mp ok
  rintro ⟨d,h⟩
  have yes := (h (outward base f) fit).mpr ⟨r,hr,s,hs,ne⟩
  obtain ⟨_,_,_,_,bad⟩ := (h (echo base f) fit).mp yes
  exact bad rfl

/-- Decisions are allowed to depend on any earlier response. -/
inductive Protocol (X : Type) where
  | answer (b : Bool)
  | ask (a q : X) (next : X → Protocol X)

def run (f : X → X → X) : Protocol X → Bool
  | .answer b => b
  | .ask a q next => run f (next (f a q))

theorem adaptive_limit (base : X) (t : Log X) (ok : Consistent t) (r s : Row X)
    (hr : r ∈ t) (hs : s ∈ t) (ne : r.a ≠ s.a) :
    ¬ ∃ d : Protocol X, ∀ g : Mechanism X X X,
      Fits t (output g) → (run (output g) d = true ↔ Change t g) := by
  rintro ⟨d,h⟩
  exact active_limit base t ok r s hr hs ne ⟨fun f => run f d,h⟩

/- If the query apparatus has direct access to the initial selection,
   the capacity argument is invalid, even with one nominal inner state. -/
theorem bypass (t : Log X) (ok : Consistent t) :
    ∃ read : X → Unit → Unit → X → X,
    Fits t (fun a q => read a () () q) := by
  obtain ⟨f,h⟩ := (consistency_iff t).mp ok
  exact ⟨fun a _ _ => f a,h⟩

/- A common background must be maintained between matched trials.
   Without this, every consistent table can be read from background. -/
theorem confounding (t : Log X) (ok : Consistent t) :
    ∃ f : X → X → X → X, (∀ a b e q, f a e q = f b e q) ∧
      Fits t (fun a q => f a a q) := by
  obtain ⟨f,h⟩ := (consistency_iff t).mp ok
  exact ⟨fun _ e => f e,fun _ _ _ _ => rfl,h⟩

/- Invisibility of changes that the questions do not resolve. -/
theorem quiet_world_twins (a b : X) (ne : a ≠ b) (k : Nat) (pos : 0 < k) :
    ∃ g f : Mechanism X X (Fin k), output g = output f ∧
      g.outside a ≠ g.outside b ∧ f.outside a = f.outside b := by
  exact ⟨⟨id,fun _ => ⟨0,pos⟩,fun _ _ q => q⟩,
    ⟨fun _ => a,fun _ => ⟨0,pos⟩,fun _ _ q => q⟩,rfl,ne,rfl⟩

end OD.Influence
