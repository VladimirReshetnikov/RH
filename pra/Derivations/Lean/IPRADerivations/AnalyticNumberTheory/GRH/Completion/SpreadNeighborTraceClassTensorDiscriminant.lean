import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassTensorDivisor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryDiscriminant

/-! The trace determinant of the binary order tensored with the full cyclotomic power basis. Positivity and the unit condition are proved at the actual integral tensor, without a tensor determinant formula. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul)
open GaussianRationalFiberVandermonde (delta)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
variable {n : ℕ} {Γ : List (Fm PTm n)} {q i j k r : PTm n}

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open SpreadNeighborCyclotomic (basis_metric)
open SpreadNeighborKronecker (kron subst_kron integers)
open SpreadNeighborOrdinaryBlock (block subst_block block_gram)
open SpreadNeighborCoefficientCount (block_det block_integral)
open SpreadNeighborTraceFamily.Family (discriminantOf subst_discriminantOf integral_det)
open GaussianPositiveRealArithmetic (positive_congr)
open SourceCoefficientReductionSignedScalar (signed)
open GaussianScalarDeterminant (scalarDet)
open CenteredGeometricPrimeModelGuard (totient_positive)

variable {p : PTm n}

def traceTable (q : PTm n) := kron block (core q) two (phi q) two (phi q)
def traceDisc (q : PTm n) := discriminantOf (traceTable q) (phi q*two)

ipra_subst traceTable [subst_kron,subst_core,subst_block,phi]
ipra_subst traceDisc [subst_discriminantOf,subst_traceTable,phi]

theorem tensor_measure (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] scalarDet (traceTable q) (phi q*two) ≐ signed (traceDisc q) zero := by
  have h := basis_metric hq
  have hf := totient_positive q hq
  have g := SpreadNeighborKronecker.factor hf block_gram h.andE₂
  exact integral_det (integers hf block_integral h.andE₁)
    (positive_congr (SpreadNeighborDeterminantPull.congr g).eqSymm
      (SpreadNeighborGramDeterminant.determinant _ _ _))

theorem tensor_disc_positive (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] le one (traceDisc q) := by
  have h := le_trans (le_succ_self one) hq
  exact tensor_positive (totient_positive _ h) block_integral (basis_metric h).andE₁ block_det
    (measured h) (tensor_measure h) (by ipra_le!) (disc_positive hq)

theorem tensor_prime_to (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (binary : Γ ⊢[PRAAx] neg (rem (num 9239) p ≐ zero))
    (off : Γ ⊢[PRAAx] neg (rem q p ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (traceDisc q) p ≐ zero) := by
  have h := le_trans (le_succ_self one) hq
  exact tensor_unit (totient_positive _ h) block_integral (basis_metric h).andE₁ block_det
    (measured h) (tensor_measure h) hp binary (prime_to hq hp off)

#print axioms tensor_measure
#print axioms tensor_disc_positive
#print axioms tensor_prime_to

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
