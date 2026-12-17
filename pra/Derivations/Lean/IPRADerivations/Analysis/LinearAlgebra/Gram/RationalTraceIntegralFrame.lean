import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticOrder

/-! # Integral dual frames of the elementary trace orders -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalIntegralBlocks (integerRect integer_identity integer_vcat integer_kron)
open RationalRowSampling (ones subst_ones)
open RationalSupMetric (subst_denominatorOf)
open RationalTwoByTwo (integer_square integer_negative)
open private den_congr from IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks
open private ones_at from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOnesSquare
open private integral from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticIntegral

namespace TraceOrder

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : TraceOrder n}

def integralFrame (A : TraceOrder n) := integerRect A.frame A.rows A.dim

theorem tensor_frame (a : Γ ⊢[PRAAx] A.integralFrame) (b : Γ ⊢[PRAAx] B.integralFrame) :
    Γ ⊢[PRAAx] (A.tensor B).integralFrame :=
  integer_kron a b

theorem binary_frame (e : PTm n) : Γ ⊢[PRAAx] (binary e).integralFrame :=
  integer_identity _

theorem integer_ones (m : PTm n) : Γ ⊢[PRAAx] integerRect (ones m) one m := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_ones,subst_denominatorOf,subst_cell]
  exact den_congr (ones_at hi hj) (integral one)

theorem cyclotomic_frame (p m s : PTm n) : Γ ⊢[PRAAx] (cyclotomic p m s).integralFrame :=
  integer_kron (integer_vcat (integer_identity m) (integer_ones m)) (integer_identity s)

theorem quadratic_frame (c d x y z t : PTm n) :
    Γ ⊢[PRAAx] (RationalQuadratic.tables c d x y z t).integralFrame := by
  have leg (a b : PTm n) : Γ ⊢[PRAAx] integerRect (RationalQuadratic.leg a b) two two :=
    integer_square (integral a) (integral zero) (integral b) (integral zero)
  have corner : Γ ⊢[PRAAx] integerRect RationalQuadratic.corner two two :=
    integer_square (integral one) (integer_negative (integral one)) (integral zero) (integral one)
  exact integer_vcat (integer_vcat (leg x y) (leg z t)) corner

#print axioms tensor_frame
#print axioms binary_frame
#print axioms cyclotomic_frame
#print axioms quadratic_frame

end TraceOrder

end LeanProofs.IPRA.Analysis.RationalMetricGraph
