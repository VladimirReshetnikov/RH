import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDecodedImage

/-! # Read an integral matrix by searching the original filtered rows -/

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

variable {K : PTm 2} {N x : PTm n} {A : PTm (n+1)}

def matchedMatrix (K : PTm 2) (N x : PTm n) (key A : PTm (n+1)) :=
  Syn.subst (replaceIndex (matching K N x key)) A

theorem matched_integer (key : PTm (n+1))
    (rows : Γ ⊢[PRAAx] onRows K N x (integerMatrix A (Syn.shift q))) :
    Γ ⊢[PRAAx] onRows K N x (integerMatrix (matchedMatrix K N x key A) (Syn.shift q)) := by
  apply onRows_match key rows
  intro Δ _ selected _
  rw [subst_integerMatrix,replace_shift] at selected
  exact selected

variable {Δ : List (Fm PTm (n+1))} {L s d B : PTm (n+1)}

def columnKey (A B L s d : PTm n) := rectKey (matMul A B s s d) s d L

theorem correct_of_rows
    (hi : Δ ⊢[PRAAx] integerMatrix (matchedMatrix K N x (columnKey A B L s d) A) s)
    (eq : Δ ⊢[PRAAx] rectKey A s s L ≐
      rectKey (matchedMatrix K N x (columnKey A B L s d) A) s s L) :
    let read := rowDecoder K x (columnKey A B L s d) A
    Δ ⊢[PRAAx] correctResidue A (readReduction read (Syn.shift (context N)) A B L s d) L s :=
  correct_of_match hi eq (rowDecoder_at _ _ _ _ _)

#print axioms matched_integer
#print axioms correct_of_rows

end LeanProofs.IPRA.Analysis.RationalSplitColumn
