import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.ProjectedDifference
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.RationalDifferenceLine

/-! # Removing polar terms from tests of projected differences

A term constant on a grid line may have arbitrary denominators.
Subtracting the same value at every point of that line leaves the
test unchanged on every column. The resulting equality composes
by transitivity as further lines are removed. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.SpreadTensorMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricProjector)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_zero_right matMul_zero_right)
open RationalLocalExceptional (matMul_add_left)
open SpreadRamifiedTrace (incidence incidence_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem remove_line (F U H N c z f a u b : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (ha : Γ ⊢[PRAAx] lt a f)
    (hu : Γ ⊢[PRAAx] lt u (pw (succ z) (monus f (succ a))))
    (hb : Γ ⊢[PRAAx] lt b (c*pw (succ z) a))
    (split : let m := c*pw (succ z) f
      let B := incidence (succ z) (c*pw (succ z) a) u b m
      Γ ⊢[PRAAx] matEq F (matAdd U (matMul H B N one m) N m) N m) :
    let m := c*pw (succ z) f
    let k := c*pw z f
    let X := rational c z f
    Γ ⊢[PRAAx] matEq (matMul F X N m k) (matMul U X N m k) N k := by
  intro m k X
  let B := incidence (succ z) (c*pw (succ z) a) u b m
  have kill := matEq_trans (matMul_assoc H B X N one m k)
    (matEq_trans (matMul_congr_right H N one k (incidence_zero c z f a u b hc hz ha hu hb))
      (matMul_zero_right N one k H))
  exact matEq_trans (matMul_congr_left X N m k split)
    (matEq_trans (matMul_add_left U _ X N m k)
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) kill) (matAdd_zero_right _ N k)))

theorem line_integral (p T G V A U H N L r c z f a u b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (ha : Γ ⊢[PRAAx] lt a f)
    (hu : Γ ⊢[PRAAx] lt u (pw (succ z) (monus f (succ a))))
    (hb : Γ ⊢[PRAAx] lt b (c*pw (succ z) a))
    (split : let m := c*pw (succ z) f
      let B := incidence (succ z) (c*pw (succ z) a) u b m
      let F := matMul (matMul T (metricProjector G V L r) N L L) A N L m
      Γ ⊢[PRAAx] matEq F (matAdd U (matMul H B N one m) N m) N m)
    (int : Γ ⊢[PRAAx] integralRect p U N (c*pw (succ z) f)) :
    Γ ⊢[PRAAx] integralRect p (matMul T (projected G V A L r c z f) N L (c*pw z f)) N (c*pw z f) :=
  reduced_integral p T G V A U N L r c z f hp (remove_line _ U H N c z f a u b hc hz ha hu hb split) int

#print axioms remove_line
#print axioms line_integral

end LeanProofs.IPRA.Analysis.SpreadTensorMatrix
