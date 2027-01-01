import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalEmbeddedDeterminantNorm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianProjectionGain
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianScaledAdjoint
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalRelativeTwoTerm
import IPRADerivations.Foundations.IntervalBranch

/-! # Scaling a projected adjoint

The adjoint of an isometry and the orthogonal projection onto a
column span are contractions. An integral factor contributes its
square to the gain before the final Gaussian scalar is applied. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra (matId matScale)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector (adjoint gram)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorSize (onto)
open LeanProofs.IPRA.Foundations.IntervalBranch (below of_lt of_le)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalMetric (qnormSq subst_qnormSq qnegative subst_qnegative)
open GaussianRationalRelativeTwoTerm (norm_negative)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowElimination (shape)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalGaussianEmbedding (embed)
open RationalLogarithmRate (under top bottom)
open RationalRepresentationOrder (natCode_nonneg_rat)
open RationalScalarDeterminantGaussianEmbedding (norm_embed)
open RationalSignedInteger (natCode natCode_multiply natCode_order)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B U m k s c C Y J z : PTm n} {b : ZT n}

/-- A zero sign index keeps the scalar, any positive index negates it. -/
def signedScale (ε z : PTm n) := below ε one z (qnegative z)

ipra_subst signedScale

theorem signedScale_norm (ε z : PTm n) :
    Γ ⊢[PRAAx] qnormSq (signedScale ε z) ≐ qnormSq z := by
  unfold signedScale
  ipra_cases lt_or_le ε one as [pos,neg]
  · ipra_rw [of_lt _ _ pos] using [subst_qnormSq]
  · ipra_rw [of_le _ _ neg] using [subst_qnormSq]
    exact norm_negative _

theorem squaredGain_natural_scale
    (h : Γ ⊢[PRAAx] squaredGain A k m (fraction one one))
    (hc : Γ ⊢[PRAAx] le (c*c) C) :
    Γ ⊢[PRAAx] squaredGain (matScale (embed (natCode c)) A k m) k m (fraction C one) := by
  have norm := (norm_embed (Γ := Γ) (natCode c)).eqTrans (natCode_multiply c c)
  have bound := rationalLE_congr norm.eqSymm (.eqRefl _) (natCode_order _ _ hc)
  have gain := squaredGain_scaled_fraction (D := one) (A := C) (B := one) h bound (le_refl one)
  ipra_rw [one_mul C] at gain using [subst_squaredGain,subst_fraction]
  exact gain

theorem squaredGain_projected_adjoint_ceiling (hj : Γ ⊢[PRAAx] le one J)
    (price : Γ ⊢[PRAAx] under C Y J b) (hb : Γ ⊢[PRAAx] shape B k s)
    (iso : Γ ⊢[PRAAx] gram U m k ≐ matId k) (hc : Γ ⊢[PRAAx] le (c*c) C)
    (hz : Γ ⊢[PRAAx] rationalLE (qnormSq z) (fraction one Y)) :
    Γ ⊢[PRAAx] squaredGain (matScale z (matScale (embed (natCode c))
      (rightMap (onto B k s) (adjoint U m k) k k m) k m) k m) k m
      (fraction (top J b) (bottom J b)) := by
  have h := squaredGain_adjoint (natCode_nonneg_rat one) (squaredGain_of_unit_gram iso)
  exact squaredGain_scaled_ceiling hj price
    (squaredGain_natural_scale (squaredGain_left_onto hb h) hc) hz

theorem squaredGain_projected_adjoint_exact (hj : Γ ⊢[PRAAx] le one J)
    (price : Γ ⊢[PRAAx] under C Y J b) (hb : Γ ⊢[PRAAx] shape B k s)
    (iso : Γ ⊢[PRAAx] gram U m k ≐ matId k) (hc : Γ ⊢[PRAAx] le (c*c) C)
    (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one Y) :
    Γ ⊢[PRAAx] squaredGain (matScale z (matScale (embed (natCode c))
      (rightMap (onto B k s) (adjoint U m k) k k m) k m) k m) k m
      (fraction (top J b) (bottom J b)) :=
  squaredGain_projected_adjoint_ceiling hj price hb iso hc
    (rationalLE_congr hz.eqSymm (.eqRefl _) (reflexive _))

#print axioms subst_signedScale
#print axioms signedScale_norm
#print axioms squaredGain_natural_scale
#print axioms squaredGain_projected_adjoint_ceiling
#print axioms squaredGain_projected_adjoint_exact

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
