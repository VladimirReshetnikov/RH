import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDecodedEntry

/-! # Select an integral matrix by its full residue without a compatibility assumption -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalIntegralBlocks (integerRect integer_mul)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalBlockTriangular (matAdd_comm matAdd_congr_matEq)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel matSub)
open RationalLatticeBox (rectKey rectKey_same rectKey_quotient rectQuotient)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {X R Z M q t W G ctx : PTm n} {decoder : PTm 2}

open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows)
open LeanProofs.IPRA.Foundations.PackedRows (matching replaceIndex replace_shift onRows_match
  rowDecoder rowDecoder_at context)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
open RationalLatticeBox (subst_rectKey)

variable {K : PTm 2} {N x : PTm n} {A : PTm (n+1)}

def matrixScore (A : PTm (n+1)) (M q : PTm n) :=
  rectKey A (Syn.shift q) (Syn.shift q) (Syn.shift M)

theorem score_selection (M : PTm n)
    (rows : Γ ⊢[PRAAx] onRows K N x (integerMatrix A (Syn.shift q))) :
    let key := matrixScore A M q
    let R := inst2 (rowDecoder K x key A) key (Syn.shift (context N))
    Γ ⊢[PRAAx] onRows K N x (correctResidue A R (Syn.shift M) (Syn.shift q)) := by
  intro key R
  apply onRows_match key rows
  intro Δ _ selected hit
  rw [subst_integerMatrix,replace_shift] at selected
  simp only [key,matrixScore,subst_rectKey,replace_shift] at hit
  exact correct_of_match selected hit.eqSymm (rowDecoder_at K N x key A)

#print axioms score_selection

end LeanProofs.IPRA.Analysis.RationalSplitColumn
