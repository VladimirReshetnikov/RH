import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLower

/-! # Additivity and the scalar action on combinations of lower maps -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d j i a z : PTm n} {T : PTm 2}

theorem lower_keeps (U : PTm 2) (t w : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] scalarRows T p d z) (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) :
    Γ ⊢[PRAAx] lower U T p m d t (succ j) i w z ≐ lower U T p m d t j i w z := by
  have e := lower_extended U T t w z hp (a := zero) (pw_one_le hp d) hi
  have r : Γ ⊢[PRAAx] extended p m d j zero i ≐ i := (congrAdd (zero_mul _) (.eqRefl _)).eqTrans (zero_add _)
  ipra_rw [r,h.andE₁] at e using [subst_lower,subst_add,subst_mul]
  exact e.eqTrans ((add_eq _ _ _ (.eqRefl _) (mul_zero _ _ _ _ hp)).eqTrans
    (add_zero hp (lower_lt _ _ _ _ _ _ _ _ _ hp)))

theorem lower_add (U : PTm 2) (m t j i a w : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] scalarRows T p d z) :
    Γ ⊢[PRAAx] lower U T p m d t j (add p d (m+j) i a) w z ≐
      add p t d (lower U T p m d t j i w z) (lower U T p m d t j a w z) := by
  refine matrixSum_add _ _ _ _ _ _ _ _ _ hp ?_
  ipra_enter [hk] with [hp,h] using [subst_lowerData,subst_inst2,subst_add,subst_scalarRows]
  refine (lowerTerm_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (add_eq _ _ _ (lowerTerm_at _ _ _ _ _ _ _ _ _ _)
      (lowerTerm_at _ _ _ _ _ _ _ _ _ _)).eqSymm)
  exact (mul_eq _ _ _ _ (.eqRefl _) (scalar_column_add _ _ hp h (shifted_index _ hk))).eqTrans
    (mul_add _ _ _ _ _ _ hp)

theorem lower_scaled (U : PTm 2) (m t j i w : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] scalarRows T p d z) (ha : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] lower U T p m d t j (scaled p m d j (inst2 T a z) i) w z ≐
      mul p t d d (lower U T p m d t j i w z) (inst2 T a z) := by
  refine matrixSum_mul _ _ _ _ _ _ _ _ _ hp ?_
  ipra_enter [hk] with [hp,h,ha] using
    [subst_lowerData,subst_inst2,subst_mul,subst_scaled,subst_scalarRows]
  refine (lowerTerm_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (mul_eq _ _ _ _ (lowerTerm_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqSymm)
  exact (mul_eq _ _ _ _ (.eqRefl _) (scalar_column_scaled _ hp h ha (shifted_index _ hk))).eqTrans
    (mul_assoc _ _ _ _ _ _ _ hp).eqSymm

theorem lower_advance (U : PTm 2) (m t j i w : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] scalarRows T p d z) (ha : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] lower U T p m d t (succ j) (advance p m d j a (inst2 T a z) i) w z ≐
      mul p t d d (add p t d (lower U T p m d t j i w z) (inst2 U j w)) (inst2 T a z) :=
  (lower_extended U T t w z hp ha (scaled_lt _ _ _ _ _ hp)).eqTrans
    ((add_eq _ _ _ (lower_scaled _ _ _ _ _ _ hp h ha) (.eqRefl _)).eqTrans
      (add_mul _ _ _ _ _ _ hp).eqSymm)

#print axioms lower_keeps
#print axioms lower_add
#print axioms lower_advance

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
