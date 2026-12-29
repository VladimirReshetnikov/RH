import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalResidueTriangle

/-! # Prime-power congruence of scalar matrices

Only the scalar difference needs to be integral. The diagonal entries
inherit its valuation bound and the off-diagonal entries agree exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (diagMat_diag diagMat_off)
open RationalMatrixScaling (scalarMat subst_scalarMat constVec constVec_at)
open RationalMatrixTraceAndProjectors (subst_matSub matSub_at)
open RationalPrimeDivisibility (agreesAt subst_agreesAt agree_self agree_congr atLeast_of_sDivisible)
open RationalPrimeSumFloor (subst_atLeast floor_of_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k x y : PTm n}

theorem scalarMat_modAt (m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] agreesAt p k x y) :
    Γ ⊢[PRAAx] modAt p k (scalarMat x m) (scalarMat y m) m m := by
  unfold modAt bound boundRow
  ipra_enter [hi,hj] with [hp,eq] using [subst_prime,subst_agreesAt,subst_matSub,
    subst_scalarMat,subst_cell,subst_atLeast]
  ipra_scope [i,j] _ _ shifting [p,k,x,y,m]
  refine floor_of_equal _ _ _ _ hp (rationalEq_of_eq
    (matSub_at (scalarMat x' m') (scalarMat y' m') m' m' i j hi hj)) (atLeast_of_sDivisible hp ?_)
  change _ ⊢[PRAAx] agreesAt p' k' (cell (scalarMat x' m') i j) (cell (scalarMat y' m') i j)
  ipra_cases eq_or_ne i j as [e,ne] with [hp,eq,hi,hj]
  · exact agree_congr
      ((diagMat_diag m' (constVec x' m') i j hi hj e).eqTrans (constVec_at x' m' i hi)).eqSymm
      ((diagMat_diag m' (constVec y' m') i j hi hj e).eqTrans (constVec_at y' m' i hi)).eqSymm eq
  exact agree_congr (diagMat_off m' (constVec x' m') i j hi hj ne).eqSymm
    (diagMat_off m' (constVec y' m') i j hi hj ne).eqSymm (agree_self _ _ _ hp)

#print axioms scalarMat_modAt

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
