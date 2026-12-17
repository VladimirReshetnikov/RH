import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareZeroProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralBasisTrace

/-! # A square-zero reduction lies in the radical of the trace pairing -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalCyclicAction (commutes)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerBasis subst_integerBasis integerBasis_at integer_star_basis
  integral_of_integer)
open RationalMatrixAlgebra
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal)
open RationalStarAlgebraTraceForm (regRep subst_regRep regRep_comm regRep_stdCol isStarAlg
  subst_isStarAlg basisTraceGram subst_basisTraceGram basisTraceGram_mul_regRep_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u C h x p i j : PTm n}

theorem gram_cell (hp : Γ ⊢[PRAAx] prime p) (star : Γ ⊢[PRAAx] isStarAlg E u C h)
    (basis : Γ ⊢[PRAAx] integerBasis E h) (ic : Γ ⊢[PRAAx] integerMatrix C h)
    (a : Γ ⊢[PRAAx] integralRect p (regRep E h x) h h)
    (sq : Γ ⊢[PRAAx] bound p (matMul (regRep E h x) (regRep E h x) h h h) h h (ZT.ofNat one))
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat one)
      (cell (matMul (basisTraceGram E C h) (regRep E h x) h h h) i j) := by
  have b := integral_of_integer hp (integerBasis_at basis hj)
  have c := integral_of_integer hp (integer_star_basis star ic (integerBasis_at basis hi) hi)
  have e := regRep_stdCol E h j hj
  have comm : Γ ⊢[PRAAx] commutes (regRep E h x) (entry E j) h :=
    matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm e))
      (matEq_trans (regRep_comm _ _ _ _ _ star.andE₁) (matMul_congr_left _ _ _ _ e))
  exact floor_of_equal _ _ _ _ hp (basisTraceGram_mul_regRep_at _ _ _ _ _ _ _ star hi hj)
    (trace_test hp a sq b comm c (regRep_comm _ _ _ _ _ star.andE₁))

theorem gram_radical (hp : Γ ⊢[PRAAx] prime p) (star : Γ ⊢[PRAAx] isStarAlg E u C h)
    (basis : Γ ⊢[PRAAx] integerBasis E h) (ic : Γ ⊢[PRAAx] integerMatrix C h)
    (a : Γ ⊢[PRAAx] integralRect p (regRep E h x) h h)
    (sq : Γ ⊢[PRAAx] bound p (matMul (regRep E h x) (regRep E h x) h h h) h h (ZT.ofNat one)) :
    Γ ⊢[PRAAx] bound p (matMul (basisTraceGram E C h) (regRep E h x) h h h) h h (ZT.ofNat one) := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,star,basis,ic,a,sq] using [subst_prime,subst_isStarAlg,
    subst_integerBasis,subst_integerMatrix,subst_integralRect,subst_regRep,subst_matMul,
    subst_bound,subst_atLeast,subst_cell,subst_basisTraceGram]
  exact gram_cell hp star basis ic a sq hi hj

#print axioms gram_cell
#print axioms gram_radical

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
