import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectionValuation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRegularValuation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRamifiedDescent

/-! # The two actions and the projection in a tensor algebra -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalIntegralBlocks (integerBasis subst_integerBasis)
open RationalKroneckerProduct (matKron matKron_congr_matEq matMul_matKron matKron_sub_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq)
open RationalMatrixValuation
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg
  inRegAlg_mul inRegAlg_sub blockMetric regRep algCoords isRatAlg_leftUnit inRegAlg_regRep
  inRegAlg_congr_matEq algCoords_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S T E F a b h k L P : PTm n}

theorem left_regular (s : Γ ⊢[PRAAx] isCommRatAlg E a h) (t : Γ ⊢[PRAAx] isCommRatAlg F b k)
    (pos : Γ ⊢[PRAAx] le one (h*k)) (reg : Γ ⊢[PRAAx] inRegAlg E a h S) :
    Γ ⊢[PRAAx] inRegAlg (tensorBasis E F h k) (simpleTensor a b h k) (h*k) (leftTensor S h k) := by
  have eq := matEq_trans (tensor_action E F (algCoords S a h) b pos)
    (matKron_congr_matEq (matEq_symm reg) (isRatAlg_leftUnit t.andE₁))
  exact inRegAlg_congr_matEq eq (inRegAlg_regRep _ _ _ _ (tensor_algebra s.andE₁ t.andE₁ pos))

theorem leftTensor_mul (S T h k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (leftTensor S h k) (leftTensor T h k) (h*k) (h*k) (h*k))
      (leftTensor (matMul S T h h h) h k) (h*k) (h*k) :=
  matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _)
    (matKron_congr_matEq (matEq_refl _ _ _) (matMul_id_left _ _ _))

theorem projection_bound (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (low : Γ ⊢[PRAAx] bound p (matSub S (matMul S (matMul a L h one h) h h h) h h)
      h h (ZT.ofNat one)) :
    let A := leftTensor S h k
    Γ ⊢[PRAAx] bound p (matSub A (matMul A (lineMap a L h k) (h*k) (h*k) (h*k)) (h*k) (h*k))
      (h*k) (h*k) (ZT.ofNat one) := by
  intro A
  have b := tensor_zero_right hp low (of_integral hp (integralRect_identityMat p k hp))
  exact of_equal hp (matEq_trans (matSub_congr_matEq (matEq_refl _ _ _) (leftTensor_mul _ _ _ _))
    (matEq_symm (matKron_sub_left _ _ _ _ _ _ _))) b

theorem projected_unit (L P : PTm n) (s : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (t : Γ ⊢[PRAAx] isCommRatAlg F b k) (pos : Γ ⊢[PRAAx] le one (h*k)) :
    let u := simpleTensor a b h k
    let v := algCoords P u (h*k)
    let B := blockMetric (regRep F k (readLine L v h k)) h k
    Γ ⊢[PRAAx] matEq (matMul B u (h*k) (h*k) one) (matMul (lineMap a L h k) v (h*k) (h*k) one)
      (h*k) one := by
  intro u v B
  have reg := right_action F (readLine L v h k) s pos
  exact matEq_trans (matMul_congr_left u _ _ _ (matEq_symm reg))
    (matEq_trans (algCoords_regRep _ _ _ _ (tensor_algebra s.andE₁ t.andE₁ pos))
      (matEq_symm (line_action _ _ _ pos)))

#print axioms left_regular
#print axioms projection_bound
#print axioms projected_unit

end LeanProofs.IPRA.Analysis.RationalMetricGraph
