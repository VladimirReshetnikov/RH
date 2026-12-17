import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorProjection

/-! # A repeated block from projection of the unit image -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalIntegralBlocks (integerBasis subst_integerBasis)
open RationalKroneckerProduct (integralRect_matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq)
open RationalMatrixValuation
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg
  inRegAlg_mul inRegAlg_sub blockMetric regRep algCoords isRatAlg_leftUnit inRegAlg_regRep
  inRegAlg_congr_matEq algCoords_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S T E F a b h k L P : PTm n}

theorem project_approximation (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] isCommRatAlg E a h) (t : Γ ⊢[PRAAx] isCommRatAlg F b k)
    (pos : Γ ⊢[PRAAx] le one (h*k)) (be : Γ ⊢[PRAAx] integerBasis E h)
    (bf : Γ ⊢[PRAAx] integerBasis F k) (reg : Γ ⊢[PRAAx] inRegAlg E a h S)
    (il : Γ ⊢[PRAAx] integralRect p L one h)
    (unit : Γ ⊢[PRAAx] bound p (simpleTensor a b h k) (h*k) one (ZT.ofNat zero))
    (low : Γ ⊢[PRAAx] bound p (matSub S (matMul S (matMul a L h one h) h h h) h h)
      h h (ZT.ofNat one))
    (r : Γ ⊢[PRAAx] inRegAlg (tensorBasis E F h k) (simpleTensor a b h k) (h*k) P)
    (w : Γ ⊢[PRAAx] bound p P (h*k) (h*k) (ZT.ofNat zero)) :
    let v := algCoords P (simpleTensor a b h k) (h*k)
    Γ ⊢[PRAAx] approximation p S F P h k (readLine L v h k) := by
  intro v
  have iv := product_zero_right hp w unit
  have read := integralRect_matKron _ _ _ _ _ _ _ hp il (integralRect_identityMat p k hp)
  ipra_rw [one_mul k] at read using [subst_integralRect]
  have ib := integral_regRep hp bf (integral_left hp read iv)
  have br := right_regular (readLine L v h k) s t pos
  have alg := tensor_algebra s.andE₁ t.andE₁ pos
  have mul := inRegAlg_mul alg (left_regular s t pos reg) (inRegAlg_sub r br)
  exact .andI ib (regular_bound hp (tensor_integral be bf) mul
    (projection_error hp (projection_bound k hp low) (projected_unit L P s t pos) iv))

/-- A single rank-one congruence on the left order suffices for all regular
operators in the product. The right coordinate is read directly from P. -/
theorem allApprox_of_projection (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] isCommRatAlg E a h) (t : Γ ⊢[PRAAx] isCommRatAlg F b k)
    (pos : Γ ⊢[PRAAx] le one (h*k)) (be : Γ ⊢[PRAAx] integerBasis E h)
    (bf : Γ ⊢[PRAAx] integerBasis F k) (reg : Γ ⊢[PRAAx] inRegAlg E a h S)
    (il : Γ ⊢[PRAAx] integralRect p L one h)
    (unit : Γ ⊢[PRAAx] bound p (simpleTensor a b h k) (h*k) one (ZT.ofNat zero))
    (low : Γ ⊢[PRAAx] bound p (matSub S (matMul S (matMul a L h one h) h h h) h h)
      h h (ZT.ofNat one)) :
    Γ ⊢[PRAAx] allApprox p S E F a b h k := by
  unfold allApprox
  ipra_enter [r,w] with [hp,s,t,pos,be,bf,reg,il,unit,low] using [subst_prime,subst_isCommRatAlg,
    subst_integerBasis,subst_inRegAlg,subst_integralRect,subst_bound,subst_simpleTensor,subst_matSub,
    subst_matMul,subst_tensorBasis,subst_hasApprox,ZT.subst_ofNat]
  ipra_scope P sh _
  refine .exI (readLine (sh L) (algCoords P (simpleTensor (sh a) (sh b) (sh h) (sh k))
    (sh h*sh k)) (sh h) (sh k)) ?_
  simp only [subst_approximation,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  exact project_approximation hp s t pos be bf reg il unit low r w

#print axioms project_approximation
#print axioms allApprox_of_projection

end LeanProofs.IPRA.Analysis.RationalMetricGraph
