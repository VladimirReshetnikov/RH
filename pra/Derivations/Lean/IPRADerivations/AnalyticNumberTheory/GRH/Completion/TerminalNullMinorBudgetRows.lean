import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetUnit

/-! Construct the matrix that scales row i of a unimodular
rational frame by p raised to its specified row exponent. The order
of its actual determinant is exactly the sum of these exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero subst_value)
open Blend (realNonzero subst_realNonzero)
local notation "ν" => RationalPrimeValuation.value
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianScalarDeterminantColumnScaling (weightedColumns determinant_scale_columns)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianScalarDeterminant (scalar_det_canonical)
open RationalDeterminantPrimeIntegral (integralMatrix inverseAgreement)
open private weightedRow from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantColumnScaling

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaleCell : PTm 3 :=
  qmul (inst2 scales (var 0) (fstT (var 2))) (cell (sndT (var 2)) (var 0) (var 1))

def scaleRows (p A u h : PTm n) := table scaleCell h h (pairT (pairT p u) A)
ipra_subst scaleRows

theorem scale_cell (p A u h i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (scaleRows p A u h) i j ≐
      qmul (inst2 scales i (pairT p u)) (cell A i j) := by
  refine (table_lookup scaleCell _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [scaleCell,subst_qmul,subst_cell,subst_inst2]
  apply qmul_congr _ (.eqRefl _)
  exact Prf.eqSymm (by ipra_eval [scales,subst_visibleNat,subst_entry])

theorem scaled_columns (p A u h : PTm n) :
    Γ ⊢[PRAAx] weightedColumns scales (transpose A h h)
      (transpose (scaleRows p A u h) h h) h (pairT p u) := by
  unfold weightedColumns weightedRow
  ipra_enter [hj,hi] using [subst_transpose,subst_scaleRows]
  refine (transpose_lookup _ _ _ _ _ hj hi).eqTrans ?_
  exact (scale_cell _ _ _ _ _ _ hi hj).eqTrans
    (qmul_congr (.eqRefl _) (transpose_lookup _ _ _ _ _ hj hi).eqSymm)

theorem scaled_price (p A B u h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralMatrix p A h) (hb : Γ ⊢[PRAAx] integralMatrix p B h)
    (inv : Γ ⊢[PRAAx] inverseAgreement A B h) :
    let T := RationalRowSpanGaussianEmbedding.matrix A h h
    Γ ⊢[PRAAx] priced p (scalarDet (scaleRows p T u h) h) (weight u h) := by
  intro T
  have col := scaled_columns (Γ := Γ) p T u h
  have eq := (scalar_det_transpose (scaleRows p T u h) h).eqSymm.eqTrans
    ((determinant_scale_columns _ _ _ _ _ col).eqTrans
      (qmul_congr (.eqRefl _) (scalar_det_transpose T h)))
  exact priced_congr eq (add_zero _).eqSymm (priced_mul hp (scalar_det_canonical _ _)
    (scale_price p u h hp) (unit_price p A B h hp ha hb inv))

#print axioms scale_cell
#print axioms scaled_columns
#print axioms scaled_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
