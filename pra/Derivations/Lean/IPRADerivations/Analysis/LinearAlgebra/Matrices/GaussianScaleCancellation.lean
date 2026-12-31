import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixScaleGain
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra

/-! # Cancelling a rational growth factor in a matrix estimate

A matrix with squared gain at most R (P/B)² can be scaled by
any complex number of modulus at most (a/b) (B/P). The resulting
bound R (a/b)² does not depend on P or B. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra (matScale)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEuclideanDistanceName (fraction_order)
open GaussianRationalMetric (bounded squaredTolerance)
open RationalAlgebra (multiply_associative)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply multiply_monotone)
open RationalGaussianEmbedding (scalarZero)
open RationalNonnegativePowers (fraction_multiply)
open RationalOrderLaws (product_nonneg)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m k R a b P B z : PTm n}

theorem squared_ratio_cancel (a : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (squaredTolerance P B) (squaredTolerance (a*B) (b*P))) (squaredTolerance a b) := by
  have h₁ := Common.one_le_mul _ _ hB hB
  have h₂ := Common.one_le_mul _ _ hb hp
  have h₃ := Common.one_le_mul _ _ h₂ h₂
  refine rationalLE_congr (fraction_multiply _ _ _ _ h₁ h₃).eqSymm (.eqRefl _) ?_
  exact fraction_order _ _ _ _ (Common.one_le_mul _ _ h₁ h₃)
    (Common.one_le_mul _ _ hb hb) (by ipra_le!)

theorem squaredGain_cancel_scale (hp : Γ ⊢[PRAAx] le one P)
    (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b)
    (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (h : Γ ⊢[PRAAx] squaredGain A m k (multiply R (squaredTolerance P B)))
    (hz : Γ ⊢[PRAAx] bounded z (a*B) (b*P)) :
    Γ ⊢[PRAAx] squaredGain (matScale z A m k) m k (multiply R (squaredTolerance a b)) := by
  have pos := fraction_order (Γ := Γ) zero one (P*P) (B*B) (le_refl _)
    (Common.one_le_mul _ _ hB hB) (by ipra_le!)
  refine squaredGain_mono (squaredGain_matScale_le h (product_nonneg hr pos) hz) ?_
  exact rationalLE_congr (multiply_associative _ _ _).eqSymm (.eqRefl _)
    (multiply_monotone _ _ _ (nonneg_num_of_rationalLE_zero hr) (squared_ratio_cancel a hp hB hb))

theorem squaredGain_scale_ratio (a : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b)
    (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (h : Γ ⊢[PRAAx] squaredGain A m k (multiply R (squaredTolerance P B))) :
    Γ ⊢[PRAAx] squaredGain (matScale (radiusPoint (a*B) (b*P)) A m k) m k
      (multiply R (squaredTolerance a b)) :=
  squaredGain_cancel_scale hp hB hb hr h (radius_bounded _ _ (Common.one_le_mul _ _ hb hp))

#print axioms squared_ratio_cancel
#print axioms squaredGain_cancel_scale
#print axioms squaredGain_scale_ratio

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
