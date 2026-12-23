import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisIntegerFrame
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRowPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortCopies

/-! # Completing a prescribed number of class coordinates

Use the first v rows of the class dictionary for pivot selection.
The existing right inverse for all class coordinates certifies this
smaller table. The same pivot history reads an integer basis. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalFullRowInverse (prefix_rank)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)
open GaussianRectangularIdentity (inclusion)
open RationalFullRankSolver (fullColumns)
open RationalIntegerTable (integralCells row lift)
open SourceCoefficientReductionIntegerReading (subst_integral)
open SourceCoefficientReductionSearch (searchResult)
open SpreadNeighborRepeatedColumns (subst_copies)
open TerminalReferenceGram (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d c v : PTm n}

theorem class_prefix_span (hs : Γ ⊢[PRAAx] searchResult D d)
    (hv : Γ ⊢[PRAAx] le one v) (fit : Γ ⊢[PRAAx] le v (count D d*c)) :
    let w := width D d*c
    Γ ⊢[PRAAx] rank (transpose (classColumns D d c) v w) w v ≐ v :=
  prefix_rank fit (class_span D d c hs (OrderTactics.one_le_of_mul_left (le_trans hv fit)))

theorem class_prefix_integral (fit : Γ ⊢[PRAAx] le v (count D d*c)) :
    Γ ⊢[PRAAx] integralCells (classColumns D d c) v (width D d*c) := by
  unfold integralCells row
  ipra_enter [hi,hj] with [fit] using [classColumns,subst_copies,subst_count,
    subst_coefficients,subst_width,subst_integral,subst_cell]
  ipra_scope [i,j] sh Δ
  exact Short.classes_integral (sh D) (sh d) (sh c) i j (lt_of_lt_of_le hi fit) hj

def classFrame (D d c v r : PTm n) :=
  lift (frame (inclusion v r) (classColumns D d c) v r (width D d*c)) v v

ipra_subst classFrame [RationalIntegerTable.subst_lift,subst_frame,GaussianRectangularIdentity.subst_inclusion,
  classColumns,subst_copies,subst_coefficients,subst_width,subst_count]

theorem class_frame_full (r : PTm n) (hs : Γ ⊢[PRAAx] searchResult D d)
    (hv : Γ ⊢[PRAAx] le one v) (fit : Γ ⊢[PRAAx] le v (count D d*c)) :
    Γ ⊢[PRAAx] fullColumns (classFrame D d c v r) v v :=
  integer_frame_full (inclusion_integral v r) (class_prefix_integral fit) (class_prefix_span hs hv fit)

#print axioms class_prefix_span
#print axioms class_prefix_integral
#print axioms class_frame_full

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
