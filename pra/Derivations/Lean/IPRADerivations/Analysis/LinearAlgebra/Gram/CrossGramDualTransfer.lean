import IPRADerivations.Analysis.LinearAlgebra.Gram.CrossGramLower
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramProductError

/-! # Use a fixed rectangular dual on a nearby sample

The dual acts on the original table with at most half of the
allowed identity error. Choose the precision for the new sample
using only the dual bound and the dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.Analysis.GaussianGramEstimates

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianCharacteristicFactorBounds (entryDistances rowDistances entry_distance_at subst_entryDistances)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable)
open GaussianScalarRectangularDeterminant (rectangular_product_lookup subst_rectangularProduct)
open SpreadOrthogonalProjector (gram adjoint adjoint_at subst_adjoint)
open TerminalRowGramVariation (entriesBounded entry_bound_at subst_entriesBounded entriesClose
  entry_close_at subst_entriesClose)
open TerminalRowMinorGram (crossGram)
open TerminalRowWeightedGram (subst_weightedAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y Z b m H E D i j : PTm n}

def dualDemand (b m H E : PTm n) := succ (b*(H*E)*(two*tolerance m))

theorem cross_change (x : Γ ⊢[PRAAx] entriesBounded X b m H)
    (hd : Γ ⊢[PRAAx] le one D) (close : Γ ⊢[PRAAx] entriesClose Y Z b m E D)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] distanceBounded (cell (crossGram one X Y b m zero) i j)
      (cell (crossGram one X Z b m zero) i j) (b*(H*E)) D := by
  refine distance_congr (rectangular_product_lookup (adjoint X b m) Y b m i j hi hj).eqSymm
    (rectangular_product_lookup (adjoint X b m) Z b m i j hi hj).eqSymm (.eqRefl _) (.eqRefl _) ?_
  unfold scalarDot
  ipra_qsum_dist (H*E) D [ht] with [hd,x,close,hi,hj] using
    [subst_entriesBounded,subst_entriesClose,subst_adjoint,subst_scalarData]
  have bound := bound_congr (adjoint_at _ _ _ _ _ ht hi).eqSymm (.eqRefl _) (.eqRefl _)
    (point_bound _ _ _ (le_refl _) (entry_bound_at _ _ _ _ _ _ x ht hi))
  exact distance_congr (scalar_body_at _ _ _ _ _).eqSymm (scalar_body_at _ _ _ _ _).eqSymm
    (.eqRefl _) (.eqRefl _) (distance_mul_left_one hd bound (entry_close_at _ _ _ _ _ _ _ _ close ht hj))

theorem dual_transfer (x : Γ ⊢[PRAAx] entriesBounded X b m H)
    (near : Γ ⊢[PRAAx] entryDistances (crossGram one X Z b m zero) (identityTable m)
      m one (two*tolerance m))
    (hd : Γ ⊢[PRAAx] le (dualDemand b m H E) D)
    (close : Γ ⊢[PRAAx] entriesClose Y Z b m E D) :
    Γ ⊢[PRAAx] entryDistances (crossGram one X Y b m zero) (identityTable m) m one (tolerance m) := by
  unfold entryDistances rowDistances
  unfold dualDemand tolerance at hd
  ipra_enter [hi,hj] with [x,near,hd,close] using [subst_entriesBounded,subst_entriesClose,
    subst_entryDistances,subst_identityTable,crossGram,subst_rectangularProduct,subst_weightedAdjoint,
    tolerance,GaussianCharacteristicSensitivity.subst_sensitivity]
  ipra_scope [i,j] sh Δ shifting [m]
  have h : Δ ⊢[PRAAx] le one (tolerance m') := Common.one_le_succ _
  have t := Common.one_le_mul _ _ Common.one_le_two h
  have d := le_trans (Common.one_le_succ _) hd
  have dist := cross_change x d close hi hj
  have a := distance_radius_mono _ _ _ _ one _ d t
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (le_succ_self _) hd)) dist
  have total := distance_triangle_same _ _ _ _ _ _ t a (entry_distance_at _ _ _ _ _ _ _ near hi hj)
  have cmp : Δ ⊢[PRAAx] le ((one+one)*tolerance m') (one*(two*tolerance m')) :=
    le_congr (.eqRefl _) (by ipra_ring) (le_refl _)
  exact distance_radius_mono _ _ _ _ _ _ t h cmp total

#print axioms cross_change
#print axioms dual_transfer

end LeanProofs.IPRA.Analysis.GaussianGramEstimates
