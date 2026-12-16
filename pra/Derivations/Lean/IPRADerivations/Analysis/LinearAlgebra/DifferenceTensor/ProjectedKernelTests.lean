import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.DifferenceRestrictedCost
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.ProjectedDifference

/-! # Exact restriction of a test after projection

The projected short columns detect equality of operators on all
arrays in the line kernel. Their image also realizes the maximum
local cost for the composite operator on integral inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.SpreadTensorMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricProjector)
open RationalLocalClearing (clearCost)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open SpreadRamifiedTrace (costBound subst_costBound kernel tested least_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def composite (T G V A N L r m : PTm n) :=
  matMul (matMul T (metricProjector G V L r) N L L) A N L m

ipra_subst composite

theorem reduced_on_kernel (T G V A U N L r c z f Y k : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (eq : Γ ⊢[PRAAx] reduces T G V A U N L r c z f)
    (h : Γ ⊢[PRAAx] kernel c z f Y k) :
    let m := c*pw (succ z) f
    Γ ⊢[PRAAx] matEq (matMul T (matMul (metricProjector G V L r)
      (matMul A Y L m k) L L k) N L k) (matMul U Y N m k) N k := by
  intro m
  let P := metricProjector G V L r
  let F := composite T G V A N L r m
  have assoc := matEq_trans (Γ := Γ) (matMul_assoc (matMul T P N L L) A Y N L m k)
    (matMul_assoc T P (matMul A Y L m k) N L L k)
  exact matEq_trans (matEq_symm (matEq_trans (tested F N c z f Y k hc hz h) assoc))
    (matEq_trans (matMul_congr_left _ N _ k eq) (tested U N c z f Y k hc hz h))

theorem projected_maximum (p T G V A N L r c z f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    let F := composite T G V A N L r (c*pw (succ z) f)
    let k := c*pw z f
    let Y := projected G V A L r c z f
    Γ ⊢[PRAAx] costBound p F N c z f (clearCost p (matMul T Y N L k) N k) := by
  intro F k Y
  have eq := reduced_test T G V A F N L r c z f (Γ := Γ) (matEq_refl _ _ _)
  ipra_rw [clearCost_congr_matEq p _ _ N k hp eq] using [subst_costBound]
  exact SpreadRamifiedTrace.maximum p F N c z f hp hc hz

theorem projected_least (p T G V A N L r c z f a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (b : Γ ⊢[PRAAx] costBound p (composite T G V A N L r (c*pw (succ z) f)) N c z f a) :
    let k := c*pw z f
    Γ ⊢[PRAAx] le (clearCost p (matMul T (projected G V A L r c z f) N L k) N k) a := by
  intro k
  let F := composite T G V A N L r (c*pw (succ z) f)
  have eq := reduced_test T G V A F N L r c z f (Γ := Γ) (matEq_refl _ _ _)
  exact le_congr (clearCost_congr_matEq p _ _ N k hp eq).eqSymm (.eqRefl _)
    (least_bound p F N c z f a hp hc hz b)

#print axioms reduced_on_kernel
#print axioms projected_maximum
#print axioms projected_least

end LeanProofs.IPRA.Analysis.SpreadTensorMatrix
