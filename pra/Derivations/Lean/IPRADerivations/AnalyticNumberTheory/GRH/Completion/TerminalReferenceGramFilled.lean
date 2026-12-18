import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRectangularIdentity
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSide

/-! The filled class table has its stated shape independently
of the input codes. One in-range nonzero maximal row minor
therefore suffices for a bounded inverse at a reference label. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicFactorBounds (entryBounds)
open GaussianRationalFiberVandermonde (table_shape)
open GaussianRationalHorner (qzero)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowElimination (shape)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarIdentityDeterminant (identityEntries)
open SpreadOrthogonalProjector (gram)
open TerminalFillingMinorAction (selectionIn)
open TerminalGeneratorFilling (filled)
open TerminalGeneratorSide (reference)
open TerminalRowMinor (rowMinor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filled_shape (F X c b N k : PTm n) :
    Γ ⊢[PRAAx] shape (filled F X c b N k) (b*c) k := by
  unfold filled TerminalSourceShortNorm.stackedRows
  exact table_shape _ _ _ _

theorem reference_shape (F P m i c b N k G X r : PTm n) :
    Γ ⊢[PRAAx] shape (reference F P m i c b N k G X r) (b*c) k :=
  filled_shape _ _ _ _ _ _

theorem from_minor (F P m i c b N k G X r J : PTm n) (p : Γ ⊢[PRAAx] selectionIn J k (b*c))
    (h : Γ ⊢[PRAAx] neg (scalarDet (rowMinor (reference F P m i c b N k G X r) J k) k ≐ qzero)) :
    let Y := reference F P m i c b N k G X r
    let R := inverse Y (b*c) k
    let H := height Y (b*c) k
    Γ ⊢[PRAAx] le one H ⋏ entryBounds R k H ⋏ identityEntries (matrixProduct (gram Y (b*c) k) R k) k := by
  have s := reference_shape (Γ := Γ) F P m i c b N k G X r
  exact bounded_inverse _ _ _ s (rank_of_minor _ _ _ _ s p h)

#print axioms filled_shape
#print axioms reference_shape
#print axioms from_minor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
