import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimitiveEvaluation

/-! # Row programs for the two types of cyclotomic factors

Both tables use the same row program. The first standard column
normalizes every row, independently of the prime or the root. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (subst_primitivePeriod)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCyclicAction (power subst_power orbitSum subst_orbitSum)
open RationalIntegralBlocks (integral_of_integer)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q E h s m : PTm n}

def powerRowProgram : PTm 2 := evaluationRow (var 0) (var 1)

theorem powerRowProgram_at (w h : PTm n) :
    Γ ⊢[PRAAx] inst2 powerRowProgram w h ≐ evaluationRow w h := by
  ipra_eval [powerRowProgram,subst_evaluationRow]

theorem basis_rows (hq : Γ ⊢[PRAAx] prime q) (basis : Γ ⊢[PRAAx] powerBasis E h)
    (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] h ≐ s*m) (hh : Γ ⊢[PRAAx] lt one h)
    (vanish : Γ ⊢[PRAAx] matEq (orbitSum (power (entry E one) h s) h (succ m)) (zeroMat h h) h h) :
    Γ ⊢[PRAAx] primitiveRows powerRowProgram q (s*succ m) (entry E one) (stdCol h zero) h h := by
  unfold primitiveRows
  ipra_enter [root] with [hq,basis,hs,dim,hh,vanish] using [subst_prime,subst_powerBasis,
    subst_matEq,subst_orbitSum,subst_power,subst_entry,subst_zeroMat,subst_primitivePeriod,
    subst_unitEigenrow,subst_stdCol,subst_inst2]
  ipra_rw [powerRowProgram_at] using [subst_unitEigenrow]
  exact .andI (integral_of_integer hq (evaluationRow_integer _ _))
    (.andI (basis_evaluation hq basis hs dim hh vanish root)
      (eqAt hq (evaluation_unit _ (le_of_lt hh))))

theorem cyclotomic_rows (hq : Γ ⊢[PRAAx] prime q)
    (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] h ≐ s*m) (hh : Γ ⊢[PRAAx] lt one h) :
    Γ ⊢[PRAAx] primitiveRows powerRowProgram q (s*succ m)
      (entry (RationalCyclotomic.basis h s) one) (stdCol h zero) h h :=
  basis_rows hq (RationalCyclotomic.basis_power hs dim) hs dim hh (cyclotomic_sum hs dim hh)

theorem binary_rows (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] lt one h) :
    Γ ⊢[PRAAx] primitiveRows powerRowProgram q (h*two)
      (entry (RationalNegacyclic.basis h) one) (stdCol h zero) h h :=
  basis_rows hq (RationalNegacyclic.basis_power h) (le_of_lt hh)
    (Common.mul_one_right h).eqSymm hh (signed_orbit hh)

#print axioms powerRowProgram_at
#print axioms basis_rows
#print axioms cyclotomic_rows
#print axioms binary_rows

end LeanProofs.IPRA.Analysis.RationalMetricGraph
