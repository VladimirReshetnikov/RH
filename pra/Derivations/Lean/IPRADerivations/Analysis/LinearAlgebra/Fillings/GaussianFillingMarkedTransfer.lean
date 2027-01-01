import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalIntegralCoefficientCertificate
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagPadding
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingProjectionDenominator
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianKroneckerDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadInducedIdentity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixCancellation
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianIntegerProduct

/-! # Integral maps on certified marked bases

The certificate writes the full coefficient table as an integer expansion
of the marked rows and supplies a right inverse for those rows. Multiplying
these equations expresses the actual marked basis as integer combinations
of the full table. In the other direction, extraction uses identity minors. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianIntegerCell (isIntCell isIntCell_congr isIntCell_qprod isIntCell_signed subst_isIntCell)
open GaussianIntegerCells (integerRect integerRow integerCells isIntCell_delta
  integerRect_rightMap integerRect_of_same canonicalCells_of_integerRect)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianTranslatedNonconstant (recode_eq)
open RationalRowSpanGaussianEmbedding (subst_matrix)
open SpreadCodedKroneckerDeterminant (isIntCell_scalarDet)
open SpreadCodedMatrixAlgebra (canonicalCells subst_canonicalCells canonical_at)
open SpreadInducedAction (right_at)
open SpreadMatrixTrace (same row pre chain flip assoc)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingDiagramGrid (identityMatrix)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalIntegralCoefficientCertificate (certificateBit certificate_reflect diagramCertificateBit
  integerTable subst_integerTable integer_at literal_table)
open TerminalReferenceGram (literal subst_literal)
open TerminalWeylCoefficientSplit (identityFilling identityMinorTable subst_identityMinorTable
  identity_minor_lookup identity_filling_body_at splitting splitting_at subst_splitting)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R X M B U Z b N L k D P d : PTm n}

theorem signed_table_integer (U b N : PTm n) : Γ ⊢[PRAAx] integerRect (integerTable U b N) b N := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_integerTable,subst_cell]
  exact isIntCell_congr (integer_at _ _ _ _ _ hi hj).eqSymm (isIntCell_signed _ _)

theorem marked_literal (Z b N : PTm n) :
    Γ ⊢[PRAAx] same (RationalRowSpanGaussianEmbedding.matrix (literal Z b N) b N)
      (integerTable Z b N) b N := by
  unfold same row
  ipra_enter [hi,hj] using [RationalRowSpanGaussianEmbedding.subst_matrix,subst_literal,
    subst_integerTable,subst_cell]
  exact literal_table _ _ _ _ _ hi hj

private theorem cancel_section (hz : Γ ⊢[PRAAx] canonicalCells Z b N)
    (h : Γ ⊢[PRAAx] identityCells X N) :
    Γ ⊢[PRAAx] same (rightMap Z X b N N) Z b N := by
  unfold same row
  ipra_enter [hi,hj] with [hz,h] using [subst_canonicalCells,subst_identityCells,subst_rightMap,subst_cell]
  exact (right_at _ _ _ _ _ _ h hi hj).eqTrans (recode_eq _ (canonical_at hz hi hj))

/-- M = Z B and B U = I imply Z = M U, even if the cells of M and B are raw. -/
theorem marked_basis (cert : Γ ⊢[PRAAx] certificateBit U Z M B b N L ≐ one) :
    Γ ⊢[PRAAx] same (RationalRowSpanGaussianEmbedding.matrix (literal Z b N) b N)
      (rightMap M (integerTable U L N) b L N) b N := by
  have c := (certificate_reflect _ _ _ _ _ _ _).iffMp cert
  have z := canonicalCells_of_integerRect (signed_table_integer (Γ := Γ) Z b N)
  exact ipra_chain chain with flip [marked_literal Z b N,← cancel_section z c.andE₁,
    ← assoc _ _ _ _ _ _ _,SpreadNeighborCancellation.after (integerTable U L N) N c.andE₂]

theorem certificate_image_integer (cert : Γ ⊢[PRAAx] certificateBit U Z M B b N L ≐ one)
    (image : Γ ⊢[PRAAx] integerRect (rightMap R M k b L) k L) :
    Γ ⊢[PRAAx] integerRect
      (rightMap R (RationalRowSpanGaussianEmbedding.matrix (literal Z b N) b N) k b N) k N :=
  integerRect_of_same (chain (pre R k (marked_basis cert)) (flip (assoc _ _ _ _ _ _ _)))
    (integerRect_rightMap image (signed_table_integer U L N))

theorem flag_buffer_image_integer (H : PTm n)
    (image : Γ ⊢[PRAAx] integerRect
      (rightMap R (flagTable D d) k (retainedFillingCount D d) (succ (flagDegree D d)))
        k (succ (flagDegree D d))) :
    Γ ⊢[PRAAx] integerRect (rightMap R (flagBuffer D d H) k (retainedFillingCount D d) (succ H))
      k (succ H) :=
  integerRect_of_same (chain (pre R k (flag_buffer_factor D d H)) (flip (assoc _ _ _ _ _ _ _)))
    (integerRect_rightMap image (GaussianRectangularIdentity.integer _ _))

/-- The common horizon used by the certificate may exceed the original flag degree. -/
theorem marked_image_integer
    (cert : Γ ⊢[PRAAx] diagramCertificateBit D P (diagramRadix D d) d N U Z ≐ one)
    (image : Γ ⊢[PRAAx] integerRect
      (rightMap R (flagTable D d) k (retainedFillingCount D d) (succ (flagDegree D d)))
        k (succ (flagDegree D d))) :
    let r := retainedFillingCount D d
    Γ ⊢[PRAAx] integerRect (rightMap R (RationalRowSpanGaussianEmbedding.matrix (literal Z r N) r N)
      k r N) k N :=
  certificate_image_integer cert (flag_buffer_image_integer _ image)

theorem identity_minor_integer (P Q h : PTm n) :
    Γ ⊢[PRAAx] integerCells (identityMinorTable P Q h) h := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] using [subst_identityMinorTable,subst_cell]
  exact isIntCell_congr (identity_minor_lookup _ _ _ _ _ hi hj).eqSymm (isIntCell_delta _ _)

theorem identity_filling_integer (P Q H d : PTm n) :
    Γ ⊢[PRAAx] isIntCell (identityFilling P Q H d) := by
  refine isIntCell_qprod _ _ _ ?_
  ipra_enter [_hi]
  exact isIntCell_congr (identity_filling_body_at _ _ _ _).eqSymm
    (isIntCell_scalarDet (identity_minor_integer _ _ _))

theorem splitting_integer (P Q H d N b : PTm n) :
    Γ ⊢[PRAAx] integerRect (splitting P Q H d N b) N b := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_splitting,subst_cell]
  exact isIntCell_congr (splitting_at _ _ _ _ _ _ _ _ hi hj).eqSymm
    (identity_filling_integer _ _ _ _)

/-- The target extraction has integral entries for any ordering of the marked rows. -/
theorem extracted_integer (D P d N : PTm n)
    (hx : Γ ⊢[PRAAx] integerRect X (retainedFillingCount D d) k) :
    Γ ⊢[PRAAx] integerRect (rightMap (identityMatrix D P d N) X N (retainedFillingCount D d) k)
      N k :=
  integerRect_rightMap (splitting_integer _ _ _ _ _ _) hx

#print axioms signed_table_integer
#print axioms marked_literal
#print axioms cancel_section
#print axioms marked_basis
#print axioms certificate_image_integer
#print axioms flag_buffer_image_integer
#print axioms marked_image_integer
#print axioms identity_minor_integer
#print axioms identity_filling_integer
#print axioms splitting_integer
#print axioms extracted_integer

end LeanProofs.IPRA.Analysis.GaussianFillingAction
