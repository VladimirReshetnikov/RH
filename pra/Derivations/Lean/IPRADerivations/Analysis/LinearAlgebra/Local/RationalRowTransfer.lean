import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormalizedEigenrow
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAssembleRows

/-! # Reading normalized eigenrows from an assembled matrix

Matrix equality transports both congruences. Equality of the cell
codes also preserves the integrality of the extracted row. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockMatrices (subMat subst_subMat)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalRowLookup (assembleRows subst_assembleRows assembleRows_row_at assembleRows_row)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k A X m L R w r i z : PTm n}

theorem unitEigenrow_congr (hq : Γ ⊢[PRAAx] prime q)
    (iL : Γ ⊢[PRAAx] integralRect q L one m) (eq : Γ ⊢[PRAAx] matEq L R one m)
    (h : Γ ⊢[PRAAx] unitEigenrow q k A X m R w) :
    Γ ⊢[PRAAx] unitEigenrow q k A X m L w := by
  refine .andI iL (.andI ?_ ?_)
  · exact transAt hq (eqAt hq (matMul_congr_left A one m m eq)) (transAt hq h.andE₂.andE₁
      (eqAt hq (scaleMat_congr_matEq (rationalEq_refl (natCode w)) (matEq_symm eq))))
  · exact transAt hq (eqAt hq (matMul_congr_left X one m one eq)) h.andE₂.andE₂

theorem assembled_eigenrow (F : PTm 2) (hq : Γ ⊢[PRAAx] prime q) (hi : Γ ⊢[PRAAx] lt i r)
    (h : Γ ⊢[PRAAx] unitEigenrow q k A X m (inst2 F i z) w) :
    Γ ⊢[PRAAx] unitEigenrow q k A X m (subMat (assembleRows F r m z) i zero one m) w := by
  refine unitEigenrow_congr hq ?_ (assembleRows_row F m z hi) h
  have il := h.andE₁
  unfold integralRect integralRectRow
  ipra_enter [ha,hj] with [hi,il] using
    [subst_subMat,subst_assembleRows,subst_integralRect,subst_inst2,subst_integral,subst_cell]
  exact integral_congr (.eqRefl _) (assembleRows_row_at F _ hi ha hj).eqSymm
    (integralRect_at il ha hj)

#print axioms unitEigenrow_congr
#print axioms assembled_eigenrow

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
