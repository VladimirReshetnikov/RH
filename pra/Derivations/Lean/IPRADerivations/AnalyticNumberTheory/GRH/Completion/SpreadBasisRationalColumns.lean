import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisCoefficients
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIntegralCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramRadix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianIntegerSpan
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows

/-! The marked polynomial coefficients give an explicit spanning family
of ordinary rational integer columns. The marking certificate gives a
right inverse, with no choice of a minor or additional search. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose)
open RationalFullRankSolver (fullColumns rightInverse right_inverse)
open RationalIntegralBlocks (integerRect)
open RationalIntegerTable (integralCells row lift subst_lift)
open RationalMatrixAlgebra (matEq matMul identityMat)
open SourceCoefficientReductionIntegerReading (subst_integral)
open SourceCoefficientReductionIntegralCoefficients (coefficient_table_integral)
open SourceCoefficientReductionSearch (searchResult)
open TerminalDiagramRadix (diagramRadix)
open TerminalReferenceGram (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)} (D d : PTm n)

def generators := lift (coefficients D d) (count D d) (width D d)

ipra_subst generators [subst_lift,subst_coefficients,subst_count,subst_width]

theorem integral_cells :
    Γ ⊢[PRAAx] integralCells (coefficients D d) (count D d) (width D d) := by
  unfold integralCells row
  ipra_enter [hi,hj] using [subst_count,subst_width,subst_integral,subst_cell,subst_coefficients]
  ipra_scope [i,j] sh Δ
  exact coefficient_table_integral (marked (sh D) (sh d)) (diagramRadix (sh D) (sh d)) (sh d)
    (count (sh D) (sh d)) (horizon (sh D) (sh d)) i j hi (Order.le_of_lt_succ hj)

theorem generators_integer :
    Γ ⊢[PRAAx] integerRect (generators D d) (count D d) (width D d) :=
  RationalIntegerTable.integer _ _ _

theorem generators_span (hs : Γ ⊢[PRAAx] searchResult D d) :
    let k := count D d
    let s := width D d
    Γ ⊢[PRAAx] fullColumns (transpose (generators D d) k s) s k :=
  RationalIntegerTable.spans (integral_cells D d) (coefficient_span D d hs)

theorem generators_right_inverse (hs : Γ ⊢[PRAAx] searchResult D d) :
    let k := count D d
    let s := width D d
    let W := generators D d
    Γ ⊢[PRAAx] matEq (matMul W (rightInverse W k s) k s k) (identityMat k) k k :=
  right_inverse _ _ _ (generators_span D d hs)

#print axioms generators_integer
#print axioms generators_right_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
