import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPowerEvaluationFactors
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticOrder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDifferenceFrobenius

/-! # Normalized evaluation on a quadratic order

The companion and its conjugate sum to the identity and their product
is c times the identity. Reading the resulting quadratic relation on
the first column gives the last column test for any root modulo p^k. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq)
open RationalBorderScale (border)
open RationalCyclicAction (power power_succ subst_power)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerBasis_at integral_of_integer)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left matMul_add_right)
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixValuation (power_one modAt cancelAt transAt eqAt symmAt natAt nat_scale_add)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (stdCol)
open RationalTwoByTwo (sum_square high)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k c w m : PTm n}

namespace RationalQuadratic

theorem companion_relation (c : PTm n) :
    let U := entry (basis c) one
    Γ ⊢[PRAAx] matEq (matAdd (border c two) (power U two two) two two)
      (power U two one) two two := by
  have sum : Γ ⊢[PRAAx] matEq (matAdd (conjugate c) (companion c) two two)
      (identityMat two) two two := by
    refine matEq_trans ?_ unit_matrix
    unfold conjugate companion unitMatrix
    apply sum_square <;> ipra_natcode
  intro U
  have mul := matEq_trans (matMul_congr_right (conjugate c) two two two
    (power_one (Γ := Γ) (companion c) two)) (matEq_trans (norm c) (scaled_border c))
  unfold U
  ipra_rw [basis_one c] using [subst_matEq,subst_matAdd,subst_power]
  exact ipra_chain matEq_trans [
    matAdd_congr_matEq (matEq_symm mul) (matEq_of_eq (power_succ (companion c) two one)),
    matEq_symm (matMul_add_left _ _ _ _ _ _),
    matMul_congr_left _ _ _ _ sum, matMul_id_left _ _ _]

#print axioms companion_relation

end RationalQuadratic

namespace RationalMetricGraph

theorem readFirst_add (w m A B : PTm n) :
    Γ ⊢[PRAAx] matEq (readFirst w m (matAdd A B m m))
      (matAdd (readFirst w m A) (readFirst w m B) one one) one one :=
  matEq_trans (matMul_congr_right _ _ _ _ (matMul_add_left _ _ _ _ _ _))
    (matMul_add_right _ _ _ _ _ _)

theorem readFirst_border (w c : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] matEq (readFirst w m (border c m)) (border c one) one one := by
  refine matEq_trans (matMul_congr_right _ _ _ _ (scaleMat_mul_right _ _ _ _ _ _)) ?_
  refine matEq_trans (scaleMat_mul_left _ _ _ _ _ _) ?_
  exact scaleMat_congr_matEq (rationalEq_refl _)
    (matEq_trans (matMul_congr_right _ _ _ _ (matMul_id_left _ _ _)) (evaluation_unit w hm))

theorem quadratic_last (hp : Γ ⊢[PRAAx] prime p)
    (root : Γ ⊢[PRAAx] rem (w*w+c) (pw p k) ≐ rem w (pw p k)) :
    Γ ⊢[PRAAx] modAt p k (readFirst w two (power (entry (RationalQuadratic.basis c) one) two two))
      (scaleMat (natCode (pw w two)) (identityMat one) one one) one one := by
  have cols := generator_cyclic (RationalQuadratic.power_basis (Γ := Γ) c)
  have eq : Γ ⊢[PRAAx] rem (c + pw w two) (pw p k) ≐ rem (pw w one) (pw p k) :=
    ipra_chain [rem_of_eq (add_comm _ _),rem_of_eq (congrAdd (Common.pw_two w) (.eqRefl _)),
      root,← rem_of_eq (Common.pw_one w)]
  have scalar := natAt hp (integralRect_identityMat p one hp) eq
  refine cancelAt (S := border c one) hp ?_
  refine transAt hp (eqAt hp ?_) (symmAt hp (transAt hp (eqAt hp (nat_scale_add _ _ _ _ _)) scalar))
  exact ipra_chain matEq_trans [
    matAdd_congr_matEq (matEq_symm (readFirst_border w c Common.one_le_two)) (matEq_refl _ _ _),
    matEq_symm (readFirst_add _ _ _ _), readFirst_congr w (RationalQuadratic.companion_relation c),
    evaluation_cyclic w cols high]

#print axioms readFirst_add
#print axioms readFirst_border
#print axioms quadratic_last

end RationalMetricGraph

namespace RationalSplitColumn

open RationalMetricGraph (evaluationRow evaluation_action_of_last generator_cyclic quadratic_last)

theorem quadratic_eigenrow (hp : Γ ⊢[PRAAx] prime p)
    (root : Γ ⊢[PRAAx] rem (w*w+c) (pw p k) ≐ rem w (pw p k)) :
    Γ ⊢[PRAAx] unitBasisEigenrow p k (RationalQuadratic.basis c) (stdCol two zero) two
      (evaluationRow w two) := by
  have basis := RationalQuadratic.power_basis (Γ := Γ) c
  have act := evaluation_action_of_last hp (generator_cyclic basis) (quadratic_last hp root)
  exact unitBasisEigenrow_of_evaluation hp Common.one_le_two
    (basisEigenrow_of_generator hp (RationalQuadratic.algebra c).andE₁ basis high
      (integral_of_integer hp (integerBasis_at (RationalQuadratic.integer_basis c) high)) act)

#print axioms quadratic_eigenrow

end RationalSplitColumn
end LeanProofs.IPRA.Analysis
