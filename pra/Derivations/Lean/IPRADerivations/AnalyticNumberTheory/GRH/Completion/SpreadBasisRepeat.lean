import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisCompression
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRepeatedFrame
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalCertifiedRowRank

/-! A rectangular spanning family remains spanning on any
number of independent classes. Repeat the right inverse along
with the adjoint. No square hypothesis on the family is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalCertifiedRowRank (rank_of_right_inverse)
open GaussianRationalFullRowInverse (inverse inverse_identity)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)
open SpreadNeighborRepeatedColumns (copies dual subst_copies)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point_congr)
open GaussianRationalRowIndependence (subst_transpose transpose_lookup transpose_shape)
open GaussianTranslatedNonconstant (recode_congr recode_eq recode_canonical subst_recode)
open TerminalWeylCoefficientSplit (coefficientAgreement agreement_at equalRow subst_coefficientAgreement)
open SpreadOrthogonalProjector (involution adjoint_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transpose_rank (A B k s : PTm n) (h : Γ ⊢[PRAAx] coefficientAgreement A B k s) :
    Γ ⊢[PRAAx] rank (transpose A k s) s k ≐ rank (transpose B k s) s k := by
  refine matching_rank _ _ _ _ (transpose_shape _ _ _) (transpose_shape _ _ _) ?_
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [h] using [subst_coefficientAgreement,subst_recode,subst_cell,subst_transpose]
  exact (recode_congr (transpose_lookup _ _ _ _ _ hi hj)).eqTrans
    ((agreement_at _ _ _ _ _ _ h hj hi).eqTrans (recode_congr (transpose_lookup _ _ _ _ _ hi hj)).eqSymm)

theorem double_rank (B k s : PTm n) :
    Γ ⊢[PRAAx] rank (transpose (adjoint (adjoint B k s) s k) k s) s k ≐
      rank (transpose B k s) s k := by
  refine transpose_rank _ _ _ _ ?_
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] using [subst_recode,subst_cell,subst_adjoint]
  exact (recode_congr ((adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (adjoint_at _ _ _ _ _ hi hj)).eqTrans (involution _)))).eqTrans
      (recode_eq _ (recode_canonical _))

variable (B k s c : PTm n)

def repeatedAdjoint := adjoint (copies (adjoint B k s) s k c) (s*c) (k*c)

ipra_subst repeatedAdjoint [subst_adjoint,subst_copies]

theorem adjoint_span (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] rank (transpose B k s) s k ≐ k) :
    Γ ⊢[PRAAx] rank (transpose (repeatedAdjoint B k s c) (k*c) (s*c)) (s*c) (k*c) ≐ k*c := by
  have inv := inverse_identity _ _ _ ((double_rank B k s).eqTrans h)
  exact rank_of_right_inverse _ _ _ _ (dual c hk inv)

#print axioms transpose_rank
#print axioms double_rank
#print axioms adjoint_span

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
