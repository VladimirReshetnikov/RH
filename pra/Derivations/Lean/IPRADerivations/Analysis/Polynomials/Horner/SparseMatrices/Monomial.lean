import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Synthetic

/-!
# A single monomial in right Horner evaluation

The contribution of C·Xᵉ after processing the coefficients of
indices at least k is zero for e<k and C·A^(e−k) otherwise.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Sparse

open_ipra
open RationalBlockTriangular
open RationalCyclicAction (power subst_power power_zero power_succ commute_power flip)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m C A e k : PTm n}

def slot (m C e k : PTm n) := condVal (eqb e k) C (zeroMat m m)
ipra_subst slot [subst_condVal,subst_eqb,subst_zeroMat]

def tail (m C e A k : PTm n) :=
  condVal (isLt e k) (zeroMat m m) (matMul C (power A m (monus e k)) m m m)
ipra_subst tail [subst_condVal,subst_isLt,subst_zeroMat,subst_matMul,subst_power]

theorem slot_hit (m C : PTm n) (he : Γ ⊢[PRAAx] e ≐ k) :
    Γ ⊢[PRAAx] slot m C e k ≐ C := condVal_one (eqb_of_eq he)

theorem slot_miss (m C : PTm n) (he : Γ ⊢[PRAAx] neg (e ≐ k)) :
    Γ ⊢[PRAAx] slot m C e k ≐ zeroMat m m := condVal_zero (eqb_of_ne he)

theorem tail_empty (m C A : PTm n) (h : Γ ⊢[PRAAx] lt e k) :
    Γ ⊢[PRAAx] tail m C e A k ≐ zeroMat m m := condVal_one (isLt_of_lt h)

theorem tail_value (m C A : PTm n) (h : Γ ⊢[PRAAx] le k e) :
    Γ ⊢[PRAAx] tail m C e A k ≐ matMul C (power A m (monus e k)) m m m :=
  condVal_zero (isLt_of_le h)

theorem tail_zero (m C e A : PTm n) :
    Γ ⊢[PRAAx] tail m C e A zero ≐ matMul C (power A m e) m m m := by
  refine (tail_value _ _ _ (zero_le _)).eqTrans ?_
  ipra_rw [monus_zero] using [subst_matMul,subst_power]

private theorem advance (m C A : PTm n) (h : Γ ⊢[PRAAx] lt k e) :
    Γ ⊢[PRAAx] matEq (matMul (tail m C e A (succ k)) A m m m) (tail m C e A k) m m := by
  ipra_rw [tail_value m C A h,tail_value m C A (le_of_lt h),Common.monus_succ_of_lt h,
    power_succ] using [subst_matEq,subst_matMul,subst_power]
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matMul_congr_right _ _ _ _ (flip (commute_power _ (matEq_refl _ _ _))))

theorem tail_step (m C e A k : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (slot m C e k) (matMul (tail m C e A (succ k)) A m m m) m m)
      (tail m C e A k) m m := by
  ipra_cases lt_or_le e k as [below,above]
  · ipra_rw [slot_miss m C (Common.ne_of_lt below),
      tail_empty m C A (lt_of_lt_of_le below (le_of_lt (le_refl (succ k)))),tail_empty m C A below] using
      [subst_matEq,subst_matAdd,subst_matMul]
    exact matEq_trans (matAdd_zero_left _ _ _) (matMul_zero_left _ _ _ _)
  ipra_cases lt_or_eq_of_le above as [high,hit] with [above]
  · ipra_rw [slot_miss m C (Order.ne_symm (Common.ne_of_lt high))] using [subst_matEq,subst_matAdd]
    exact matEq_trans (matAdd_zero_left _ _ _) (advance _ _ _ high)
  · have lt := lt_congr hit (.eqRefl _) (le_refl (succ k))
    ipra_rw [slot_hit m C hit.eqSymm,tail_empty m C A lt,tail_value m C A above,
      monus_eq_zero_of_eq hit,power_zero] using [subst_matEq,subst_matAdd,subst_matMul,subst_power]
    exact matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matMul_zero_left _ _ _ _))
      (matEq_trans (matAdd_zero_right _ _ _) (matEq_symm (matMul_id_right _ _ _)))

#print axioms slot_hit
#print axioms slot_miss
#print axioms tail_empty
#print axioms tail_value
#print axioms tail_zero
#print axioms tail_step

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Sparse
