import Capacity
namespace OD.Influence
variable {X : Type} [DecidableEq X]

def checkCode {M : Type} [DecidableEq M] (t : Log X) (c : X → M) : Bool :=
  t.all fun r => t.all fun s =>
    decide (c r.a = c s.a → r.q = s.q → r.y = s.y)

theorem check_iff {M : Type} [DecidableEq M] (t : Log X) (c : X → M) :
    checkCode t c = true ↔ Proper t c := by
  simp only [checkCode,List.all_eq_true,decide_eq_true_eq,Proper]

def names (t : Log X) := (t.map Row.a).eraseDups

theorem name_seen (t : Log X) (r : Row X) (hr : r ∈ t) : r.a ∈ names t :=
  List.mem_eraseDups.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩)

theorem read_id (xs : List X) (a : X) (ha : a ∈ xs) : xs[xs.idxOf a]? = some a := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : x = a
    · subst x
      simp
    · have mem := (List.mem_cons.mp ha).resolve_left (Ne.symm h)
      have no : (x == a) = false := by simp [h]
      simpa [List.idxOf_cons,no] using ih mem

theorem id_inj (xs : List X) (a b : X) (ha : a ∈ xs) (hb : b ∈ xs)
    (eq : xs.idxOf a = xs.idxOf b) : a = b := by
  have h := read_id xs a ha
  rw [eq,read_id xs b hb] at h
  exact Option.some.inj h.symm

theorem upper (t : Log X) (ok : Consistent t) :
    Colours t ((names t).length+1) := by
  let c := fun x => (⟨(names t).idxOf x,Nat.lt_succ_of_le List.idxOf_le_length⟩ :
    Fin ((names t).length + 1))
  refine ⟨c,?_⟩
  intro r hr s hs eq
  exact ok r hr s hs (id_inj _ _ _ (name_seen _ _ hr) (name_seen _ _ hs)
    (congrArg Fin.val eq))

def assignments (k : Nat) : List X → List (X → Fin (k+1))
  | [] => [fun _ => 0]
  | x :: xs => (assignments k xs).flatMap fun f =>
      (List.finRange (k+1)).map fun i => fun a => if a = x then i else f a

theorem enumerated (k : Nat) (xs : List X) (f : X → Fin (k+1)) :
    ∃ c ∈ assignments k xs, ∀ x ∈ xs, c x = f x := by
  induction xs with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons x xs ih =>
    obtain ⟨g,hg,ok⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr
      ⟨f x,List.mem_finRange _,rfl⟩⟩,?_⟩
    intro a ha
    by_cases eq : a = x
    · simp [eq]
    · simp [eq,ok a ((List.mem_cons.mp ha).resolve_left eq)]

def witness (t : Log X) (k : Nat) := (assignments k (names t)).find? (checkCode t)
def canFit (t : Log X) : Nat → Bool
  | 0 => false
  | k+1 => (witness t k).isSome

theorem witness_ok (t : Log X) (k : Nat) (c : X → Fin (k+1))
    (h : witness t k = some c) : Proper t c :=
  (check_iff _ _).mp (List.find?_some (p:=checkCode t) h)

variable [Nonempty X]

theorem canFit_iff (t : Log X) (n : Nat) : canFit t n = true ↔ Colours t n := by
  cases n with
  | zero =>
    refine iff_of_false (by simp [canFit]) ?_
    rintro ⟨c,_⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    exact Fin.elim0 (c x)
  | succ k =>
    rw [canFit]
    cases eq : witness t k with
    | some c => exact iff_of_true rfl ⟨c,witness_ok t k c eq⟩
    | none =>
      refine iff_of_false (by simp) ?_
      rintro ⟨c,hc⟩
      obtain ⟨d,hd,agree⟩ := enumerated k (names t) c
      have valid : Proper t d := by
        intro r hr s hs h
        rw [agree _ (name_seen _ _ hr),agree _ (name_seen _ _ hs)] at h
        exact hc _ hr _ hs h
      exact List.find?_eq_none.mp eq d hd ((check_iff _ _).mpr valid)

def minimum (t : Log X) := (List.range ((names t).length+2)).find? (canFit t)

theorem minimum_exact (t : Log X) (r : Nat) : minimum t = some r ↔ Least t r := by
  rw [minimum,List.find?_eq_some_iff_getElem]
  simp only [List.length_range,List.getElem_range,Bool.not_eq_true',canFit_iff]
  constructor
  · rintro ⟨yes,i,_,rfl,prior⟩ n
    constructor
    · intro col
      by_cases smaller : n < i
      · exact False.elim (Bool.eq_false_iff.mp (prior n smaller) ((canFit_iff _ _).mpr col))
      · omega
    · exact fun le => colours_mono _ le yes
  · intro least
    have yes := (least r).mpr (Nat.le_refl _)
    obtain ⟨c,hc⟩ := yes
    have bound := (least _).mp (upper t (proper_consistent hc))
    refine ⟨⟨c,hc⟩,r,by omega,rfl,?_⟩
    exact fun j small => Bool.eq_false_iff.mpr (fun hit =>
      Nat.not_le.mpr small ((least j).mp ((canFit_iff _ _).mp hit)))

theorem bad_data (t : Log X) : minimum t = none ↔ ¬ Consistent t := by
  rw [minimum,List.find?_eq_none]
  constructor
  · intro no ok
    exact no _ (List.mem_range.mpr (Nat.lt_succ_self _)) ((canFit_iff _ _).mpr (upper t ok))
  · intro bad n _ yes
    obtain ⟨_,h⟩ := (canFit_iff _ _).mp yes
    exact bad (proper_consistent h)

inductive Verdict where
  | invalidBudget
  | inconsistent
  | internalPossible
  | influence
  deriving Repr, DecidableEq

def judge (t : Log X) (k : Nat) :=
  if k = 0 then Verdict.invalidBudget
  else if !checkCode t id then Verdict.inconsistent
  else if canFit t k then .internalPossible else .influence

omit [Nonempty X] in
theorem zero_budget (t : Log X) : judge t 0 = .invalidBudget := rfl

theorem judge_exact (t : Log X) (k : Nat) (pos : 0 < k) :
    (judge t k = .inconsistent ↔ ¬ Consistent t) ∧
    (judge t k = .internalPossible ↔ ∃ g : Mechanism X Unit (Fin k), Fits t (output g)) ∧
    (judge t k = .influence ↔ Forced t k) := by
  have valid : canFit t k = true → checkCode t id = true := by
    intro yes
    obtain ⟨_,h⟩ := (canFit_iff _ _).mp yes
    exact (check_iff _ _).mpr (proper_consistent h)
  rw [← internal_only,effect_iff,← canFit_iff,Consistent,← check_iff]
  unfold judge
  rw [if_neg (Nat.ne_of_gt pos)]
  cases h : checkCode t id <;> cases g : canFit t k <;> try decide
  have z := valid g
  simp [h] at z

end OD.Influence
