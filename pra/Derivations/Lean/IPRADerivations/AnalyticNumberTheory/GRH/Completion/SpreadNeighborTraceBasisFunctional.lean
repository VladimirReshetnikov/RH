import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceBasisAtlas
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborReferenceGram

/-! Read the trace functional from the multiplication table.
The diagonal coefficient at k of multiplication by eᵢ is
the k-th coefficient of eᵢeₖ. This construction applies
before assuming that the table presents an order. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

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

open SpreadNeighborIntegral (integer subst_integer integral subst_integral)
open SpreadNeighborDiscriminantScalar (integer_signed)
open SpreadNeighborIntegralProduct (total)
open SpreadNeighborTraceFamily.Family (discriminantOf integral_det)
open GaussianPositiveRealArithmetic (positive_congr)

def diagBody (A : Structure) : PTm 2 :=
  coefficient A (var 0) (fstT (var 1)) (var 0) (sndT (var 1))

def functional (A : Structure) (F : PTm 1) : PTm 2 :=
  sum (diagBody A) (inst1 F (var 1)) (pairT (var 0) (var 1))

theorem diagonal_at (A : Structure) (k i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (diagBody A) k (pairT i z) ≐ coefficient A k i k z := by
  ipra_eval [diagBody,subst_coefficient]

theorem functional_at (A : Structure) (F : PTm 1) (i z : PTm n) :
    inst2 (functional A F) i z = sum (diagBody A) (inst1 F z) (pairT i z) := by
  change Syn.subst ![i,z] (functional A F) = _
  simp only [functional,subst_sum,subst_inst1,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem integral_weight (A : Structure) (F : PTm 1) (i z : PTm n) :
    Γ ⊢[PRAAx] integer (inst2 (functional A F) i z) := by
  rw [functional_at]
  apply total
  ipra_enter [_hk] using [subst_pairT,subst_inst1,subst_integer]
  ipra_rw [diagonal_at] using [subst_integer]
  exact integer_signed _ _

theorem integral_pairing (A : Structure) (F : PTm 1) (i j z : PTm n) :
    Γ ⊢[PRAAx] integer (pairing A (functional A F) (inst1 F z) i j z) := by
  apply total
  ipra_enter [_hk] using [subst_pos,subst_inst1,subst_integer]
  ipra_rw [body_at] using [subst_integer]
  exact SpreadNeighborIntegralProduct.multiply (integral_weight _ _ _ _) (integer_signed _ _)

def traceMatrix (A : Structure) (F : PTm 1) (z : PTm n) :=
  matrixAt A (functional A F) (inst1 F z) z

ipra_subst traceMatrix [subst_matrixAt,subst_inst1]

theorem integral_matrix (A : Structure) (F : PTm 1) (z : PTm n) :
    Γ ⊢[PRAAx] integral (traceMatrix A F z) (inst1 F z) := by
  unfold traceMatrix
  ipra_enter [hi,hj] using [subst_matrixAt,subst_inst1,subst_cell,subst_integer]
  ipra_rw [cell_at A (functional A F) _ _ _ _ hi hj] using [subst_integer]
  exact integral_pairing _ _ _ _ _

#print axioms integral_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis
