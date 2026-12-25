import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceRow
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Norm
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalNonzero
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # The scaled half-trace does not vanish on the power-basis unit -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalBlockTriangular (zeroMat zeroMat_at)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalIntegerNormalization (integerCode_congr)
open RationalMatrixAlgebra (matEq matEq_at matMul)
open RationalNonzero (nonzero_fraction_of_pos nonzero_of_rationalEq not_nonzero_of_rationalEq_zero)
open RationalPrimeValuation (nonzero_right nonzero_congr)
open RationalSignedInteger (normalize_one)
open RationalStarAlgebraTraceForm (stdCol matMul_stdCol colOfMat_at)
open Totient (phi)

theorem traceRow_live {n : ℕ} {Γ : List (Fm PTm n)} {P c h : PTm n}
    (hp : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] neg (matEq (matMul (traceRow P c h) (stdCol h zero) one h one)
      (zeroMat one one) one one) := by
  have hz : Γ ⊢[PRAAx] lt zero h := hh
  have hi : Γ ⊢[PRAAx] lt zero one := le_refl one
  have scale := (traceRow_clear P hc hz).eqTrans
    ((integerCode_congr (signed_zero hp)).eqTrans (normalize_one (ZT.ofNat (phi P))).eqSymm)
  have pos := AnalyticNumberTheory.Order.phi_positive hp
  have nz := nonzero_right (nonzero_congr scale.eqSymm
    (nonzero_fraction_of_pos pos (le_refl one)))
  let R := traceRow P c h
  have read := rationalEq_trans (matEq_at (matMul_stdCol R one h zero hz) hi hi)
    (rationalEq_of_eq (colOfMat_at R zero one zero hi))
  have prod := nonzero_of_rationalEq nz read
  ipra_enter [off] with [prod,hi]
  exact not_nonzero_of_rationalEq_zero (rationalEq_trans (matEq_at off hi hi)
    (rationalEq_of_eq (zeroMat_at one one zero zero hi hi))) prod

theorem traceRow_live_at {M : PRAModel} {x : M.V} {P c : PTm 1}
    (hp : le one P ∈ theory M x) (hc : le one c ∈ theory M x) :
    neg (matEq (matMul (traceRow P c (phi P)) (stdCol (phi P) zero) one (phi P) one)
      (zeroMat one one) one one) ∈ theory M x := by
  ipra_derive [hp,hc]
  exact traceRow_live hp hc (AnalyticNumberTheory.Order.phi_positive hp)

#print axioms traceRow_live
#print axioms traceRow_live_at

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
