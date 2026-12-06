import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithNormalizedProjection
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithPivotInverse

/-! The normalized diagonal is the same original global pivot after
division by its emitted prime power, with its actual computed inverse. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedDiagonal

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (normalizedResidueRow normalized_residue_row_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthPrimeInverse (primeInverseWord)
open HeckeColengthResidueAlgebra (productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthResiduePrimeDefect (primeDefectQuotient)
open HeckeColengthResidueSums (scalarVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueUnitLift (correctedInverse)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthSmithBasisPrefix (smithEmittedBasis)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit)
open HeckeColengthSmithElimination (smithState smithElimination smithStateField subst_smithStateField)
open HeckeColengthSmithEliminationDeterminant
  (smithStateDeterminant subst_smithStateDeterminant smithDeterminantPaid subst_smithDeterminantPaid)
open HeckeColengthSmithEliminationWidth (smith_elimination_width_succ)
open HeckeColengthSmithExponentWord (smithExponentWord smithEmittedExponent smith_exponent_word_at)
open HeckeColengthSmithMatrixMinimum
  (smithMatrixMinimum subst_smithMatrixMinimum smithMatrixCells subst_smithMatrixCells)
open HeckeColengthSmithNormalizedProjection (smithNormalizedProjection smith_normalized_projection_cell_at)
open HeckeColengthSmithPaidStage (monic_smith_paid_stage_guards)
open HeckeColengthSmithPivotInverse (monic_smith_normalized_pivot_inverse)
open HeckeColengthSmithSourceColumns (smithEmittedColumn)
open HeckeColengthSmithTriangularProjection (monic_smith_paid_emitted_diagonal_at)
open HeckeColengthSourceMinimum (minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The same finite inverse term as for the normalized global pivot. -/
def smithNormalizedDiagonalWitness (P C p H X : PTm k) : PTm k :=
  let Q := modulus P
  let d := width P
  let T := productTable P C
  let Y := residueWordVector p d (primeInverseWord P C p X)
  let I := unitVector P
  let M := productVector Q T d X Y
  correctedInverse Q T d Y (scalarVector Q d p (primeDefectQuotient Q p d I M)) H

/-- Every normalized diagonal coefficient in the literal reordered
source matrix has the exact finite inverse in the original quotient. -/
theorem monic_smith_paid_normalized_diagonal_unit (p D S A n U H W t : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (live : Γ ⊢[PRAAx] lt t n) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let N := smithNormalizedProjection P C p cap A n U
    let Z := cell N t t
    let state := smithElimination P C p cap A n U t
    let M := smithStateField state 0
    let w := succ (pred (smithStateField state 1))
    let a := quo (minimumValuationPosition p cap d (smithMatrixCells M w) (w*w)) d
    let F := normalizedResidueRow (pw p (smithMatrixMinimum p cap d M w)) d (cell M (quo a w) (rem a w))
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] productVector Q T d Z (smithNormalizedDiagonalWitness P C p H F) ≐ unitVector P) := by
  intro cap q C P Q d T N Z state M w a F input paid
  let E := smithEmittedBasis P C p cap A n U
  let old := residueMatrixProductRect P C E A n n
  let j := smithEmittedColumn P C p cap A n U t
  let m := pred (smithStateField state 1)
  let r := quo a w
  let c := rem a w
  let X := cell old t j
  let Y := cell M r c
  let e := smithMatrixMinimum p cap d M w
  let B := smithExponentWord P C p cap A n U
  let b := pw p (entry B t)
  have eqWidth := smith_elimination_width_succ P C p cap A n U t live
  have valuation : Γ ⊢[PRAAx] smithEmittedExponent P C p cap A n U t ≐ e := by
    unfold smithEmittedExponent e
    ipra_congr (smithMatrixMinimum (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, .eqRefl cap, .eqRefl d, .eqRefl M, eqWidth]
  have eqExp := (smith_exponent_word_at P C p cap A n U t live).eqTrans valuation
  have baseEq := congrAp2 powF eqExp (.eqRefl p)
  have vectors : Γ ⊢[PRAAx] normalizedResidueRow b d X ≐ normalizedResidueRow b d Y := by
    refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
    ipra_enter [digit] with [hpc, hD, found, live, input, paid]
      using [cap, q, C, P, Q, d, E, old, j, state, M, w, a, r, c, X, Y, modulus, width, subst_smithStateField]
    exact (normalized_residue_row_at _ _ _ (var 0) digit).eqTrans
      ((congrAp2 quoF (monic_smith_paid_emitted_diagonal_at _ _ _ _ _ _ _ _ _ (var 0)
        hpc hD found live input paid digit) (.eqRefl _)).eqTrans
        (normalized_residue_row_at _ _ _ (var 0) digit).eqSymm)
  have same : Γ ⊢[PRAAx] Z ≐ F := by
    refine (smith_normalized_projection_cell_at P C p cap A n U t t live live).eqTrans (vectors.eqTrans ?_)
    unfold F
    ipra_congr (normalizedResidueRow (var 0) (var 1) (var 2) : PTm 3)
      with [baseEq, .eqRefl d, .eqRefl Y]
  have guards := monic_smith_paid_stage_guards p D S A n U H W t hpc hD found live input paid
  have invert : Γ ⊢[PRAAx] productVector Q T d F (smithNormalizedDiagonalWitness P C p H F) ≐ unitVector P :=
    monic_smith_normalized_pivot_inverse p D S M w H hpc hD (Order.succ_le_succ (zero_le m)) found guards.andE₂
  refine (?_ : Γ ⊢[PRAAx] productVector Q T d Z (smithNormalizedDiagonalWitness P C p H F) ≐
    productVector Q T d F (smithNormalizedDiagonalWitness P C p H F)).eqTrans invert
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl Q, .eqRefl T, .eqRefl d, same, .eqRefl (smithNormalizedDiagonalWitness P C p H F)]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedDiagonal
