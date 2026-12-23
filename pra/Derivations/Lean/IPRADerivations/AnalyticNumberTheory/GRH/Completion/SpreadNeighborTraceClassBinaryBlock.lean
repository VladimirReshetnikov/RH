import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassNativeDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryBlock

/-! Use the binary trace matrix for the order of discriminant
−9239. Its entries are ordinary natural points, so conversion
to the signed scalar convention gives the integral matrix
required by the lattice descent. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SourceCoefficientReductionSignedScalar (signed signed_canonical)
open SpreadNeighborIntegral (integral subst_integer)
open SpreadNeighborOrdinaryBlock (block subst_block block_at blockValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_cell (i j : PTm n) (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] cell block i j ≐ signed (blockValue i j) zero :=
  (block_at i j hi hj).eqTrans (natural_signed _)

theorem block_integral : Γ ⊢[PRAAx] integral (block : PTm n) two := by
  ipra_enter [hi,hj] using [subst_block,subst_integer,subst_cell]
  ipra_rw [block_cell _ _ hi hj] using [subst_integer]
  exact SpreadNeighborNumerator.integer_of_signed (GaussianTranslatedNonconstant.recode_eq _ (signed_canonical _ _))

#print axioms block_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
