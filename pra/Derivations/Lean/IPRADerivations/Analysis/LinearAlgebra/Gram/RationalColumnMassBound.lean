import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnMassMaximum
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnBox
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalOrderCeiling
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius

/-! # A rational radius for the maximum of the column masses -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalColumnMass

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open GaussianRationalL1 (qL1 qL1_represents raw_den_positive raw_represents scalarAbs scalar_abs_represents)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open GaussianScalarOrderCut (scalar_nonnegative)
open RationalArgmin (rationalLE rationalLE_congr denominator_positive)
open RationalGaussianEmbedding (embed scalarZero bounded_embed_iff bounded_fraction_iff exact_bound embed_multiply)
open RationalIntervalMaximum (attained)
open RationalNonnegativeFiniteSums (sum_nonnegative)
open RationalOrderCeiling (cross_of_order)
open RationalRepresentations (represents_self)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M m k x A B : PTm n}

theorem nonnegative (M m j : PTm n) :
    Γ ⊢[PRAAx] rationalLE scalarZero (mass M m j) := by
  refine sum_nonnegative body m (pairT M j) ?_
  unfold RationalFiniteCauchySchwarz.nonnegativeRows
  ipra_enter [hi]
  refine rationalLE_congr (Prf.eqRefl _) (body_at _ _ (var 0)).eqSymm ?_
  exact scalar_nonnegative _ _ _ (raw_den_positive _)
    (qL1_represents _ _ _ (raw_den_positive _) (raw_represents _))

theorem maximum_nonnegative (M m : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] rationalLE scalarZero (maximum M m k) := by
  have e := (attained (r := zero) massAt (pairT M m) hk).eqTrans (massAt_eval _ _ _)
  exact rationalLE_congr (.eqRefl _) e.eqSymm (nonnegative M m _)

theorem radius_bound (m : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (bound : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (embed x) A B) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (embed (radius m x)) (A*m) (B*one) := by
  unfold radius
  ipra_rw [embed_multiply] using [subst_bounded]
  refine bounded_product _ _ _ _ _ _ hb (le_refl one) ?_ ?_
  · refine (bounded_fraction_iff A (denominator_positive x) hb
      (scalar_abs_represents x _ _ (represents_self x))).iffMpr ?_
    ipra_rw [zabs_ofNat]
    exact (bounded_embed_iff x A hb).iffMp bound
  · have h := exact_bound (Γ := Γ) (le_refl one) (natCode_represents m)
    ipra_rw [zabs_ofNat] at h using [subst_bounded]
    exact h

theorem maximum_bound (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] rationalLE (maximum M m k) (radius m x))
    (hb : Γ ⊢[PRAAx] le one B) (bound : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (embed x) A B) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (embed (maximum M m k)) (A*m) (B*one) := by
  have hd := Common.one_le_mul _ _ hb (le_refl one)
  exact (bounded_embed_iff _ _ hd).iffMpr (cross_of_order _ _ _ _ (maximum_nonnegative M m hk) h
    ((bounded_embed_iff _ _ hd).iffMp (radius_bound m hb bound)))

#print axioms nonnegative
#print axioms maximum_nonnegative
#print axioms radius_bound
#print axioms maximum_bound

end LeanProofs.IPRA.Analysis.RationalColumnMass
