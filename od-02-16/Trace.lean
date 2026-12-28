/-!
OD-02.16. One raw alphabet. The three positions record a variation,
a later question and a reply. Physics is not part of a symbol's name.
Runs start in a common background. All paths from the first position
to the final reader pass through a retained pair (outside, inside).
-/
namespace OD.Influence
variable {X W M : Type}

structure Row (X : Type) where
  a : X
  q : X
  y : X
  deriving DecidableEq, Repr

abbrev Log (X : Type) := List (Row X)

def Fits (t : Log X) (f : X → X → X) := ∀ r ∈ t, f r.a r.q = r.y
def Proper (t : Log X) (c : X → M) :=
  ∀ r ∈ t, ∀ s ∈ t, c r.a = c s.a → r.q = s.q → r.y = s.y
def Consistent (t : Log X) := Proper t id
def Colours (t : Log X) (k : Nat) := ∃ c : X → Fin k, Proper t c

structure Mechanism (X W M : Type) where
  outside : X → W
  inside : X → M
  read : W → M → X → X

def output (g : Mechanism X W M) (a q : X) := g.read (g.outside a) (g.inside a) q
def Change (t : Log X) (g : Mechanism X W M) :=
  ∃ r ∈ t, ∃ s ∈ t, g.outside r.a ≠ g.outside s.a

def Forced (t : Log X) (k : Nat) :=
  Consistent t ∧ ∀ (W : Type) (g : Mechanism X W (Fin k)), Fits t (output g) → Change t g

theorem proper_post {t : Log X} {c : X → M} (h : Proper t c)
    (d : X → W) (refine : ∀ a b, d a = d b → c a = c b) : Proper t d :=
  fun r hr s hs eq => h r hr s hs (refine _ _ eq)

theorem proper_consistent {t : Log X} {c : X → M} (h : Proper t c) : Consistent t :=
  proper_post h id (fun _ _ eq => congrArg c eq)

theorem from_readout (t : Log X) (c : X → M) (read : M → X → X)
    (h : Fits t (fun a => read (c a))) : Proper t c := by
  intro r hr s hs eq same
  have a : read (c r.a) r.q = r.y := h r hr
  rw [eq,same] at a
  exact a.symm.trans (h s hs)

theorem joint_code (t : Log X) (g : Mechanism X W M) (ok : Fits t (output g)) :
    Proper t (fun x => (g.outside x,g.inside x)) :=
  from_readout t _ (fun z => g.read z.1 z.2) ok

theorem consistent_record (t : Log X) (g : Mechanism X W M) (h : Fits t (output g)) :
    Consistent t := proper_consistent (joint_code _ _ h)

/- A partial table can be filled independently for each state and
   question. A shared default is used only at unmeasured entries. -/
def lookup [DecidableEq X] [DecidableEq M] (t : Log X) (c : X → M) (m : M) (q : X) : X :=
  match t.find? (fun r => decide (c r.a = m ∧ r.q = q)) with
  | none => q
  | some r => r.y

theorem lookup_ok [DecidableEq X] [DecidableEq M] (t : Log X) (c : X → M)
    (ok : Proper t c) : Fits t (fun a => lookup t c (c a)) := by
  intro r hr
  let pred := fun s : Row X => decide (c s.a = c r.a ∧ s.q = r.q)
  change lookup t c (c r.a) r.q = r.y
  unfold lookup
  cases h : t.find? pred with
  | none =>
    exact False.elim (List.find?_eq_none.mp h r hr (by simp [pred]))
  | some s =>
    have yes := List.find?_some h
    obtain ⟨eq,same⟩ := of_decide_eq_true yes
    exact ok s (List.mem_of_find?_eq_some h) r hr eq same

theorem realization (t : Log X) (c : X → M) :
    Proper t c ↔ ∃ read : M → X → X, Fits t (fun a => read (c a)) := by
  classical
  exact ⟨fun h => ⟨lookup t c,lookup_ok _ _ h⟩,fun ⟨read,h⟩ => from_readout _ _ read h⟩

theorem consistency_iff (t : Log X) : Consistent t ↔ ∃ f, Fits t f :=
  realization t id

theorem internal_only (t : Log X) (k : Nat) :
    Colours t k ↔ ∃ g : Mechanism X Unit (Fin k), Fits t (output g) := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨read,ok⟩ := (realization _ _).mp h
    exact ⟨⟨fun _ => (),c,fun _ => read⟩,ok⟩
  · rintro ⟨g,ok⟩
    exact ⟨g.inside,from_readout _ _ (g.read ()) ok⟩

theorem effect_iff (t : Log X) (k : Nat) :
    Forced t k ↔ Consistent t ∧ ¬ Colours t k := by
  constructor
  · rintro ⟨valid,force⟩
    refine ⟨valid,?_⟩
    intro col
    obtain ⟨g,ok⟩ := (internal_only t k).mp col
    obtain ⟨_,_,_,_,ne⟩ := force _ g ok
    exact ne rfl
  · rintro ⟨valid,no⟩
    refine ⟨valid,?_⟩
    intro W g fit
    apply Classical.byContradiction
    intro fixed
    apply no
    refine ⟨g.inside,?_⟩
    intro r hr s hs eq same
    have world : g.outside r.a = g.outside s.a := Classical.byContradiction
      fun ne => fixed ⟨r,hr,s,hs,ne⟩
    exact joint_code _ _ fit r hr s hs (Prod.ext world eq) same

theorem full_realization (t : Log X) (k : Nat) (pos : 0 < k) (ok : Consistent t) :
    ∃ g : Mechanism X X (Fin k), Fits t (output g) ∧ g.outside = id := by
  obtain ⟨f,h⟩ := (consistency_iff t).mp ok
  exact ⟨⟨id,fun _ => ⟨0,pos⟩,fun x _ => f x⟩,h,rfl⟩

theorem more_evidence (t u : Log X) (sub : t ⊆ u) (k : Nat)
    (h : Forced t k) (ok : Consistent u) : Forced u k := by
  refine ⟨ok,?_⟩
  intro W g fit
  obtain ⟨r,hr,s,hs,ne⟩ := h.2 W g (fun x hx => fit x (sub hx))
  exact ⟨r,sub hr,s,sub hs,ne⟩

end OD.Influence
