import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarCramerBound
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightInverseRank
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! # Linear recovery from a bounded left inverse

A bound E/D on all observations Av gives a bound m·U·E/D on every
input coordinate when the entries of a left inverse are bounded by U.
No bound on A, v or E relative to D is required. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianLinearRecovery

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCharacteristicFactorBounds (entryBounds entry_bound_at subst_entryBounds)
open GaussianRationalL1 (raw_den_positive raw_represents)
open GaussianRationalFiberVandermonde (delta_canonical subst_delta)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup subst_matrixProduct)
open GaussianRationalMetric (bounded subst_bounded bounded_of_cleared bounded_to_cleared)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalRightInverseRank (identityCells identityRow identity_dot)
open GaussianRationalRightMapRank (rightMap right_map_cell right_map_dot pullback pullback_at subst_pullback subst_rightMap)
open GaussianRationalRowElimination (rowDot dotBody dotData dot_body_at subst_dotData)
open GaussianScalarCramerBound (residual residual_at subst_residual)
open GaussianScalarIdentityDeterminant (identityEntries identity_entry_at subst_identityEntries)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq subst_recode recode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The square and rectangular multiplication programs read the same identity. -/
theorem right_map_identity (R A m : PTm n)
    (h : Γ ⊢[PRAAx] identityEntries (matrixProduct R A m) m) :
    Γ ⊢[PRAAx] identityCells (rightMap R A m m m) m := by
  unfold identityCells identityRow
  ipra_enter [hi,hj] with [h] using [subst_identityEntries,subst_matrixProduct,subst_rightMap,
    subst_recode,GaussianPolynomialDeterminantTerms.subst_cell,subst_delta]
  ipra_scope [i,j] sh Δ shifting [R,A,m]
  have read := (right_map_cell R' A' m' m' m' i j hi hj).eqTrans
    ((product_lookup R' A' m' i j hi hj).eqSymm.eqTrans (identity_entry_at _ _ i j h hi hj))
  exact (recode_congr read).eqTrans (recode_eq _ (delta_canonical i j))

theorem recover (R A v m U E D i : PTm n)
    (id : Γ ⊢[PRAAx] identityEntries (matrixProduct R A m) m)
    (cap : Γ ⊢[PRAAx] entryBounds R m U) (rows : Γ ⊢[PRAAx] residual A v m E D)
    (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] bounded (entry v i) (m*(U*E)) D := by
  have read := (right_map_dot R A m m m v i hi).eqSymm.eqTrans
    (identity_dot _ m v i (right_map_identity R A m id) hi)
  have den := raw_den_positive (Γ := Γ) (entry v i)
  refine bounded_of_cleared _ _ _ _ _ den hD (raw_represents _) ?_
  refine bounded_to_cleared _ _ _ _ _ den hD (recode_represents _) (bound_congr read (.eqRefl _) (.eqRefl _) ?_)
  refine QSumTactics.qsum_bounded dotBody m (dotData R (pullback A m m v) i) (U*E) D hD ?_
  ipra_enter [hj] with [hi,cap,rows,hD] using [subst_inst2,subst_dotData,subst_pullback,
    subst_residual,subst_entryBounds,subst_bounded]
  ipra_rw [dot_body_at,pullback_at _ _ _ _ _ hj] using [subst_bounded,GaussianRationalHorner.subst_qmul]
  exact bounded_product_one_left hD (entry_bound_at _ _ _ _ _ cap hi hj) (residual_at _ _ _ _ _ _ rows hj)

#print axioms right_map_identity
#print axioms recover

end LeanProofs.IPRA.Analysis.GaussianLinearRecovery
