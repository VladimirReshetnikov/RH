import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceBasisMatrix

/-! The first basis element is the unit. The zeroth row of
the computed pairing therefore returns the trace functional
itself, including the normalization on rational codes. -/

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

open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianTranslatedNonconstant (recode)
open SourceCoefficientReductionSignedScalar (signed_one)

theorem unit_coefficient (A : Structure) (ℓ j z : PTm n) :
    Γ ⊢[PRAAx] coefficient A ℓ zero j z ≐ delta j ℓ := by
  have e : Γ ⊢[PRAAx] constant A ℓ zero j z ≐ pairT (eqb ℓ j) zero :=
    sel_one (eqb_of_eq (.eqRefl zero))
  refine (upper A _ _ (zero_le j)).eqTrans ((signed_congr_parts e.fstE e.sndE).eqTrans ?_)
  ipra_rcases eq_or_ne ℓ j as h | h
  · ipra_rw [eqb_of_eq h,signed_one,delta_equal _ _ h.eqSymm] using [subst_signed]
  · ipra_rw [eqb_of_ne h,signed_zero,delta_unequal _ _ (Order.ne_symm h)] using [subst_signed]

theorem unit_row (A : Structure) (w : PTm 2) (f j z : PTm n)
    (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] cell (matrixAt A w f z) zero j ≐ recode (inst2 w j z) := by
  refine (cell_at A w _ _ _ _ (le_trans (Common.one_le_succ _) hj) hj).eqTrans
    (Prf.eqTrans ?_ (GaussianRationalMatrixFiniteSums.sum_delta w f j z hj))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ (GaussianRationalMatrixFiniteSums.deltaBody w)
    f _ (pairT j z) ?_
  ipra_enter [_hi] using [subst_pos]
  exact (body_at _ _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (unit_coefficient _ _ _ _)).eqTrans
    ((qmul_commutative _ _).eqTrans (GaussianRationalMatrixFiniteSums.delta_body_at _ _ _ _).eqSymm))

theorem basis_weight (A : Structure) (w : PTm 2) (F : PTm 1) (j z : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (inst1 F z)) :
    Γ ⊢[PRAAx] inst2 (weights (matrixProgram A w F)) j (pairT zero z) ≐ recode (inst2 w j z) := by
  refine (weights_at _ _ _ _).eqTrans ?_
  rw [program_at]
  exact unit_row _ _ _ _ _ hj

#print axioms basis_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis
