import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramApproximateInverse
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! Control the residual of an inverse of a nearby matrix. Only
the entries of the inverse need an absolute bound. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicFactorBounds (entryBounds entryDistances rowDistances
  entry_bound_at entry_distance_at subst_entryBounds subst_entryDistances)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalMatrixFiniteSums (matrixProduct scalarDot product_lookup scalar_body_at
  subst_matrixProduct subst_scalarData)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable identity_lookup
  identityEntries identity_entry_at subst_identityEntries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dot_error (A C X m i j E R H : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (e : Γ ⊢[PRAAx] entryDistances A C m E R) (b : Γ ⊢[PRAAx] entryBounds X m H)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] distanceBounded (scalarDot A X m i j) (scalarDot C X m i j) (m*(H*E)) R := by
  unfold scalarDot
  ipra_qsum_dist (H*E) R [ht] with [hr,e,b,hi,hj] using
    [subst_entryBounds,subst_entryDistances,subst_scalarData]
  have close := distance_mul_left_one hr (entry_bound_at _ _ _ _ _ b ht hj)
    (entry_distance_at _ _ _ _ _ _ _ e hi ht)
  exact distance_congr ((scalar_body_at _ _ _ _ _).eqTrans (qmul_commutative _ _)).eqSymm
    ((scalar_body_at _ _ _ _ _).eqTrans (qmul_commutative _ _)).eqSymm
    (.eqRefl _) (.eqRefl _) close

theorem residual_of_inverse (A C X m E R H : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (e : Γ ⊢[PRAAx] entryDistances A C m E R) (b : Γ ⊢[PRAAx] entryBounds X m H)
    (z : Γ ⊢[PRAAx] identityEntries (matrixProduct C X m) m) :
    Γ ⊢[PRAAx] entryDistances (matrixProduct A X m) (identityTable m) m (m*(H*E)) R := by
  unfold entryDistances rowDistances
  ipra_enter [hi,hj] with [hr,e,b,z] using
    [subst_entryDistances,subst_entryBounds,subst_identityEntries,subst_identityTable,subst_matrixProduct]
  ipra_scope [i,j] sh Δ shifting [C,X,m]
  have a := (product_lookup C' X' m' i j hi hj).eqSymm.eqTrans
    ((identity_entry_at _ _ _ _ z hi hj).eqTrans (identity_lookup m' i j hi hj).eqSymm)
  exact distance_congr (product_lookup _ _ _ _ _ hi hj).eqSymm a (.eqRefl _) (.eqRefl _)
    (dot_error _ _ _ _ _ _ _ _ _ hr e b hi hj)

#print axioms dot_error
#print axioms residual_of_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
