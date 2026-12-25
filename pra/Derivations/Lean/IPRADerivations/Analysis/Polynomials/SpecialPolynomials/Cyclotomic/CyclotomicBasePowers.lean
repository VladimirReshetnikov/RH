import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrderPairing
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBaseOperator
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasisReduction

/-! # The computed cyclotomic basis is a power basis

Below the degree, multiplication by X^i sends X^j to the standard
column indexed by i+j. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalMatrixAlgebra (matEq_trans subst_matEq)
open RationalMetricGraph (powerBasis powerRow)
open RationalStarAlgebraTraceForm (colOfMat_congr_matEq subst_colOfMat subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : PTm n}

def baseTable (P : PTm n) := multiplication one P zero (phi P)

ipra_subst baseTable [subst_multiplication,phi]

theorem base_power (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] powerBasis (baseTable P) (phi P) := by
  unfold powerBasis powerRow
  ipra_enter [hi,hj,low] with [hP] using [subst_matEq,subst_colOfMat,subst_entry,subst_stdCol,
    subst_baseTable,phi]
  exact matEq_trans (colOfMat_congr_matEq (base_operator hP hi) hj) (op_basis_low hP hi hj low)

#print axioms subst_baseTable
#print axioms base_power

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
