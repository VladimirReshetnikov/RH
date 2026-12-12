import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceBasisBlocks

/-! Produce the full frame of the regular system from a
Gram representation of the trace pairing. The dual uses
the adjugate divided by its positive determinant, before
replication across all orthogonal summands. -/

set_option autoImplicit false
set_option maxHeartbeats 95000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr_parts subst_signed)
open GaussianRationalHorner (qmul qzero subst_qmul subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborSeries.Family.Regular (Structure forms count subst_count)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborPartMatrix (table subst_table)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborSeries.Family.Regular (constant subst_constant)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadNeighborSeries.Family.Regular (count_pos)
open GaussianScalarDeterminant (scalarDet)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborGramFrame (frame diagonal)
open SpreadNeighborMetricProgram (partners)
open Interleaved (subst_columns)

variable {F D : PTm 1} {z H U b C R : PTm n}

theorem leading_gram (A : Structure) (w : PTm 2)
    (h : Γ ⊢[PRAAx] le (initial F z) (inst1 D z))
    (hf : Γ ⊢[PRAAx] le one (inst1 F z))
    (g : Γ ⊢[PRAAx] same (matrixAt A w (inst1 F z) z)
      (gram H b (inst1 F z)) (inst1 F z) (inst1 F z)) :
    let f := inst1 F z
    let m := count f
    let d := initial F z
    Γ ⊢[PRAAx] same (positiveRow A w D F z) (gram (Interleaved.columns H b f m) (b*m) d) d d := by
  dsimp only
  ipra_enter [hi,hj] with [h,hf,g] using [subst_same,subst_gram,subst_matrixAt,subst_inst1,
    subst_columns,subst_count,subst_initial,subst_positiveRow,subst_cell]
  exact (at_block A w D h hi hj).eqTrans
    (Interleaved.primal_at (count_pos _) hf g hi hj).eqSymm

theorem expanded (A : Structure) (w : PTm 2)
    (h : Γ ⊢[PRAAx] le (initial F z) (inst1 D z))
    (hf : Γ ⊢[PRAAx] le one (inst1 F z))
    (g : Γ ⊢[PRAAx] frame (matrixAt A w (inst1 F z) z) H U b (inst1 F z) C) :
    let f := inst1 F z
    let m := count f
    Γ ⊢[PRAAx] frame (positiveRow A w D F z) (Interleaved.columns H b f m) (Interleaved.columns U b f m)
      (b*m) (initial F z) C :=
  .andI (leading_gram A w h hf g.andE₁)
    (.andI (Interleaved.dual _ (count_pos _) hf g.andE₂.andE₁)
      (Interleaved.diagonal_at _ (count_pos _) hf g.andE₂.andE₂))

theorem from_det (A : Structure) (w : PTm 2)
    (h : Γ ⊢[PRAAx] le (initial F z) (inst1 D z))
    (hf : Γ ⊢[PRAAx] le one (inst1 F z))
    (g : Γ ⊢[PRAAx] same (matrixAt A w (inst1 F z) z)
      (gram H b (inst1 F z)) (inst1 F z) (inst1 F z))
    (det : Γ ⊢[PRAAx] scalarDet (matrixAt A w (inst1 F z) z) (inst1 F z) ≐ signed R zero)
    (hr : Γ ⊢[PRAAx] le one R)
    (u : Γ ⊢[PRAAx] diagonal (gram (partners H b (matrixAt A w (inst1 F z) z)
      (inst1 F z) R) b (inst1 F z)) (inst1 F z) C) :
    let f := inst1 F z
    let m := count f
    let P := partners H b (matrixAt A w f z) f R
    Γ ⊢[PRAAx] frame (positiveRow A w D F z) (Interleaved.columns H b f m) (Interleaved.columns P b f m)
      (b*m) (initial F z) C :=
  expanded A w h hf (.andI g (.andI (SpreadNeighborMetricProgram.pairing det hr g) u))

#print axioms expanded
#print axioms from_det

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis
