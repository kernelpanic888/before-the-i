import Trace
namespace OD.Influence
variable {X : Type}

def Realizable (t : Log X) (m k : Nat) :=
  ∃ g : Mechanism X (Fin m) (Fin k), Fits t (output g)

def Least (t : Log X) (r : Nat) := ∀ n, Colours t n ↔ r ≤ n

theorem colours_mono (t : Log X) {n m : Nat} (le : n ≤ m)
    (col : Colours t n) : Colours t m := by
  obtain ⟨c,ok⟩ := col
  refine ⟨fun x => ⟨(c x).val,Nat.lt_of_lt_of_le (c x).isLt le⟩,?_⟩
  apply proper_post ok
  exact fun a b eq => Fin.ext (congrArg (@Fin.val m) eq)

def join {m k : Nat} (w : Fin m) (z : Fin k) : Fin (m*k) :=
  ⟨w.val*k+z.val,by
    have le := Nat.mul_le_mul_right k w.isLt
    rw [Nat.succ_mul] at le
    omega⟩

theorem join_inj {m k : Nat} (a b : Fin m) (u v : Fin k) (eq : join a u = join b v) :
    a = b ∧ u = v := by
  have e : a.val*k+u.val = b.val*k+v.val := congrArg Fin.val eq
  have f : ∀ i j : Fin m, i.val < j.val → i.val*k + k ≤ j.val*k := by
    intro i j h
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right k h
  have same : a.val = b.val := by
    by_cases h : a.val < b.val
    · have h' := f _ _ h
      omega
    by_cases g : b.val < a.val
    · have h' := f _ _ g
      omega
    omega
  rw [same] at e
  exact ⟨Fin.ext same,Fin.ext (Nat.add_left_cancel e)⟩

def external {m k : Nat} (pos : 0 < k) (i : Fin (m*k)) : Fin m :=
  ⟨i.val / k,(Nat.div_lt_iff_lt_mul pos).mpr i.isLt⟩

def localState {m k : Nat} (pos : 0 < k) (i : Fin (m*k)) : Fin k :=
  ⟨i.val % k,Nat.mod_lt _ pos⟩

theorem join_split {m k : Nat} (pos : 0 < k) (i : Fin (m*k)) :
    join (external pos i) (localState pos i) = i := Fin.ext (Nat.div_add_mod' _ _)

theorem product_iff (t : Log X) (m k : Nat) (pos : 0 < k) :
    Realizable t m k ↔ Colours t (m*k) := by
  constructor
  · rintro ⟨g,ok⟩
    refine ⟨fun a => join (g.outside a) (g.inside a),?_⟩
    apply proper_post (joint_code _ _ ok)
    intro a b eq
    obtain ⟨w,z⟩ := join_inj _ _ _ _ eq
    exact Prod.ext w z
  · rintro ⟨c,h⟩
    obtain ⟨read,ok⟩ := (realization _ _).mp h
    let g : Mechanism X (Fin m) (Fin k) :=
      ⟨fun a => external pos (c a), fun a => localState pos (c a),
        fun w z => read (join w z)⟩
    refine ⟨g,?_⟩
    intro r hr
    change read (join (external pos (c r.a)) (localState pos (c r.a))) r.q = r.y
    rw [join_split]
    exact ok r hr

def ceilDiv (r k : Nat) := (r+k-1)/k

theorem ceiling_iff (r k m : Nat) (pos : 0 < k) :
    ceilDiv r k ≤ m ↔ r ≤ m*k := by
  unfold ceilDiv
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
  omega

theorem capacity_exact (t : Log X) (r k : Nat) (pos : 0 < k) (min : Least t r) :
    ∀ m, Realizable t m k ↔ ceilDiv r k ≤ m := by
  intro m
  rw [product_iff _ _ _ pos,min,ceiling_iff _ _ _ pos]

theorem achieved (t : Log X) (r k : Nat) (pos : 0 < k) (min : Least t r) :
    Realizable t (ceilDiv r k) k ∧ ∀ m, m < ceilDiv r k → ¬ Realizable t m k := by
  have bound := capacity_exact t r k pos min
  exact ⟨(bound _).mpr (Nat.le_refl _),fun m h w => Nat.not_le.mpr h ((bound _).mp w)⟩

theorem threshold (t : Log X) (r : Nat) (min : Least t r) (k : Nat) :
    Forced t k ↔ k < r := by
  obtain ⟨_,ok⟩ := (min r).mpr (Nat.le_refl _)
  have valid := proper_consistent ok
  rw [effect_iff,min]
  exact ⟨fun h => Nat.lt_of_not_ge h.2,fun h => ⟨valid,Nat.not_le.mpr h⟩⟩

/- Contradictions never count as positive evidence. -/
theorem incompatible (t : Log X) (bad : ¬ Consistent t) (m k : Nat) :
    ¬ Forced t k ∧ ¬ Realizable t m k :=
  ⟨fun h => bad h.1,fun ⟨g,h⟩ => bad (consistent_record _ g h)⟩

end OD.Influence
