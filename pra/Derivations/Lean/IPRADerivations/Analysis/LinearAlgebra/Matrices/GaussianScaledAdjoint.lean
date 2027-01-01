import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixScaleGain
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOperatorLogarithm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRowGramGain

/-! # Squared gain of a scaled adjoint

Scaling an isometry's adjoint costs at most the squared modulus of its
coefficient. The fraction bound keeps the original denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra (matId matScale)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector (adjoint gram)
open GaussianEuclideanDistanceName (fraction fraction_order subst_fraction)
open GaussianRationalMetric (qnormSq)
open RationalArgmin (rationalLE)
open RationalLogarithmRate (under top bottom)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open RationalRepresentationOrder (natCode_nonneg_rat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U m k z A B C D : PTm n}

theorem squaredGain_scaled_fraction
    (hu : Γ ⊢[PRAAx] squaredGain U m k (fraction D one))
    (hz : Γ ⊢[PRAAx] rationalLE (qnormSq z) (fraction A B)) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] squaredGain (matScale z U m k) m k (fraction (D*A) B) := by
  have prod := (fraction_multiply D one A B (le_refl one) hb).eqTrans
    (fraction_congr (.eqRefl _) (one_mul B))
  ipra_rw [← prod] using [subst_squaredGain]
  exact squaredGain_matScale_le hu (natCode_nonneg_rat D) hz

theorem squaredGain_scaled_adjoint (hu : Γ ⊢[PRAAx] gram U m k ≐ matId k)
    (hz : Γ ⊢[PRAAx] rationalLE (qnormSq z) (fraction A B))
    (hac : Γ ⊢[PRAAx] le A C) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] squaredGain (matScale z (adjoint U m k) k m) k m (fraction C B) := by
  have h := squaredGain_adjoint (natCode_nonneg_rat one) (squaredGain_of_unit_gram hu)
  refine squaredGain_mono (squaredGain_scaled_fraction (D := one) h hz hb)
    (fraction_order _ _ _ _ hb hb ?_)
  exact le_congr (congrMul (.eqRefl _) (one_mul A).eqSymm) (mul_comm B C) (mul_le_mul_left B hac)

variable {Y J : PTm n} {b : ZT n}

theorem squaredGain_scaled_ceiling (hj : Γ ⊢[PRAAx] le one J)
    (price : Γ ⊢[PRAAx] under C Y J b)
    (gain : Γ ⊢[PRAAx] squaredGain U m k (fraction C one))
    (hz : Γ ⊢[PRAAx] rationalLE (qnormSq z) (fraction one Y)) :
    Γ ⊢[PRAAx] squaredGain (matScale z U m k) m k (fraction (top J b) (bottom J b)) := by
  have h : Γ ⊢[PRAAx] squaredGain (matScale z U m k) m k (fraction (C*one) Y) :=
    squaredGain_scaled_fraction gain hz price.andE₁.andE₂
  ipra_rw [Common.mul_one_right] at h using [subst_squaredGain,subst_fraction]
  exact squaredGain_ceiling hj h price

theorem squaredGain_adjoint_ceiling (hj : Γ ⊢[PRAAx] le one J)
    (price : Γ ⊢[PRAAx] under C Y J b)
    (iso : Γ ⊢[PRAAx] gram U m k ≐ matId k)
    (hz : Γ ⊢[PRAAx] rationalLE (qnormSq z) (fraction one Y)) :
    Γ ⊢[PRAAx] squaredGain (matScale z (adjoint U m k) k m) k m (fraction (top J b) (bottom J b)) :=
  squaredGain_ceiling hj (squaredGain_scaled_adjoint iso hz price.andE₁.andE₁ price.andE₁.andE₂) price

#print axioms squaredGain_scaled_fraction
#print axioms squaredGain_scaled_adjoint
#print axioms squaredGain_scaled_ceiling
#print axioms squaredGain_adjoint_ceiling

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
