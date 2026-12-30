import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianUniformMeanNorm
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalMultiples
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! # Error after clearing the count in a finite mean

The pair representation of the count agrees with the natural
Gaussian point. Clearing the count multiplies a distance bound
by the count and preserves its denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianFiniteSumSquaredNorm

open_ipra

open GaussianNamedNaturalScale (natural_point_bound)
open GaussianNaturalMultiples (signed_natural)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArithmetic (recode_guard)
open RationalGaussianEmbedding (scalarZero scalar_recode_represents)
open RationalSignedInteger (natCode normalize_one represents_one code_of_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {w v A D : PTm n}

theorem count_point (m : PTm n) :
    Γ ⊢[PRAAx] pairT (natCode m) scalarZero ≐ naturalPoint m := by
  have e := code_of_value (Γ := Γ) (recode_guard _)
    (scalar_recode_represents _ _ _ (represents_one (ZT.ofNat m)))
  exact (congrPairT ((normalize_one _).eqTrans e.eqSymm) (.eqRefl _)).eqTrans (signed_natural m)

theorem count_distance (m : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded w v A D) :
    Γ ⊢[PRAAx] distanceBounded (timesCount m w) (timesCount m v) (m*A) D :=
  distance_congr (qmul_congr (count_point m).eqSymm (.eqRefl _))
    (qmul_congr (count_point m).eqSymm (.eqRefl _)) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hd (natural_point_bound m) h)

#print axioms count_point
#print axioms count_distance

end LeanProofs.IPRA.Analysis.GaussianFiniteSumSquaredNorm
