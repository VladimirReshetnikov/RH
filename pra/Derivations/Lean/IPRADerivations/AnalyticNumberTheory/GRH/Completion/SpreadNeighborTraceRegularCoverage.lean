import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceObservedPrice

/-! Recover every integral point of the regular system
from the finite list under a frame bound for the observation
and a scalar price bound at the single unit component. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum termsEqual multiply_body_at sum_multiply)
open GaussianRationalFubini (row column row_entry column_entry row_sum_at column_sum_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open SpreadNeighborSquareShell (trace subst_trace value subst_value)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadNeighborSeries.Family.Regular (Structure forms targets)
open SpreadNeighborShellList (size vector position)
open SpreadNeighborSquareShell (shell)
open SpreadNeighborColumn (canonical)
open SpreadNeighborGramFrame (frame)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadNeighborGramGap (sub_congr)

theorem regular_coverage (A : Structure) (D F P : PTm 1) (W : PTm 2) (O X z H U L C : PTm n)
    (hf : Γ ⊢[PRAAx] lt zero (inst1 F z))
    (hd : Γ ⊢[PRAAx] lt zero (inst1 D z))
    (a : Γ ⊢[PRAAx] frame O H U L (inst1 D z) C)
    (e : Γ ⊢[PRAAx] observes (actual (forms A D F)) W O (inst1 D z) (inst1 F z) z)
    (b : Γ ⊢[PRAAx] positive (qsub (naturalPoint C) (qmul (inst2 W zero z)
      (signed (inst1 P z*inst1 P z) zero))))
    (h : Γ ⊢[PRAAx] shell (forms A D F) (targets P) (inst1 F z) (inst1 D z) X z) :
    let r := position (forms A D F) (targets P) (inst1 F z) (inst1 D z) X z
    Γ ⊢[PRAAx] lt r (size (forms A D F) (targets P) (inst1 F z) (inst1 D z) C z) ⋏
      vector (forms A D F) (targets P) (inst1 F z) (inst1 D z) C z r ≐ canonical X (inst1 D z) :=
  coverage _ _ _ _ _ _ _ _ _ _ _ _ hd a e
    (positive_congr (sub_congr (.eqRefl _) (price P W _ z hf).eqSymm) b) h

#print axioms regular_coverage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
