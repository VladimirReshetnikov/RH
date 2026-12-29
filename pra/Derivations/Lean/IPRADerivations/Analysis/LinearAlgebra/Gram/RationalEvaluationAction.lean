import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationLast
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLeftEigenCongruence

/-! # A left eigenrow from a cyclic basis and a vanishing orbit

The row of powers of a nontrivial root evaluates the action on each
basis column. Only the last column uses the orbit relation. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalDivision (rationalEq_refl)
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power subst_power power_succ orbitSum)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q U w m j b s : PTm n}

theorem evaluation_step (w : PTm n) (cols : Γ ⊢[PRAAx] cyclicColumns U m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (evaluationRow w m) U one m m) (stdCol m j) one m one)
      (readFirst w m (power U m (succ j))) one one := by
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matMul_congr_right _ _ _ _ ?_)
  refine matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm (cyclic_at cols hj))) ?_
  refine matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) ?_
  exact matMul_congr_left _ _ _ _ (matEq_of_eq (power_succ U m j).eqSymm)

theorem evaluation_scaled (w : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] matEq
      (matMul (scaleMat (natCode w) (evaluationRow w m) one m) (stdCol m j) one m one)
      (scaleMat (natCode (pw w (succ j))) (identityMat one) one one) one one := by
  refine matEq_trans (scaleMat_mul_right _ _ _ _ _ _) ?_
  refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (evaluation_column w hj)) ?_
  exact matEq_trans (nat_scale_mul _ _ _ _ _)
    (nat_scale_congr _ _ _ ((mul_comm _ _).eqTrans (pw_succ w j).eqSymm))

theorem evaluation_action_of_last {k : PTm n} (hq : Γ ⊢[PRAAx] prime q)
    (cols : Γ ⊢[PRAAx] cyclicColumns U m)
    (last : Γ ⊢[PRAAx] modAt q k (readFirst w m (power U m m))
      (scaleMat (natCode (pw w m)) (identityMat one) one one) one one) :
    Γ ⊢[PRAAx] actsLeft q k U (evaluationRow w m) m one w := by
  refine of_columns hq ?_
  unfold onColumns
  ipra_enter [hj] with [hq,cols,last] using [subst_prime,subst_cyclicColumns,subst_modAt,
    subst_matMul,subst_scaleMat,subst_evaluationRow,subst_stdCol,subst_readFirst,
    subst_power,subst_natCode,subst_identityMat,pw,subst_ap2]
  refine transAt hq (eqAt hq (evaluation_step _ cols hj)) ?_
  refine transAt hq ?_ (eqAt hq (matEq_symm (evaluation_scaled _ hj)))
  ipra_cases lt_or_eq_of_le hj as [early,eq] with [hq,cols,last]
  · exact eqAt hq (evaluation_cyclic _ cols early)
  · ipra_rw [eq] using [subst_modAt,subst_readFirst,subst_power,subst_scaleMat,subst_natCode,pw,subst_ap2]
    exact last

theorem evaluation_action (hq : Γ ⊢[PRAAx] prime q) (cols : Γ ⊢[PRAAx] cyclicColumns U m)
    (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] m ≐ b*s)
    (vanish : Γ ⊢[PRAAx] matEq (orbitSum (power U m s) m (succ b)) (zeroMat m m) m m)
    (period : Γ ⊢[PRAAx] rem (pw (pw w s) (succ b)) q ≐ one)
    (ne : Γ ⊢[PRAAx] neg (rem (pw w s) q ≐ one)) :
    Γ ⊢[PRAAx] actsLeft q one U (evaluationRow w m) m one w :=
  evaluation_action_of_last hq cols (evaluation_last hq cols hs dim vanish period ne)

#print axioms evaluation_step
#print axioms evaluation_scaled
#print axioms evaluation_action_of_last
#print axioms evaluation_action

end LeanProofs.IPRA.Analysis.RationalMetricGraph
