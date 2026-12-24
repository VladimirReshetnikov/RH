import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.RationalMaskDifference

/-! # Comparing a selected reciprocal with its scaled source

The image contributes only when both the source and the extra test
are active. The source and image may use any rational codes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianEuclideanDistanceName (fraction fraction_order)
open RationalArgmin (rationalLE rationalLE_congr eq_le)
open RationalArithmetic (multiply)
open RationalDivision (multiply_eq_zero_right multiply_rationalEq_congr rationalEq_refl)
open RationalGaussianEmbedding (scalarZero)
open RationalNonnegativePowers (fraction_congr fraction_multiply)

theorem mask_mul_le {M : PRAModel} {x : M.V} {P Q : Prop} {a b q u : PTm 1}
    (hq : le one q ∈ theory M x) (hu : le one u ∈ theory M x)
    (source : RationalMask.pick M x P a (fraction one u))
    (image : RationalMask.pick M x (P ∧ Q) b (fraction one (q*u))) :
    rationalLE b (multiply (fraction one q) a) ∈ theory M x := by
  by_cases hp : P
  · have pos : rationalLE scalarZero (fraction one (q*u)) ∈ theory M x := by
      ipra_derive [hq, hu]
      exact fraction_order zero one _ _ (le_refl one) (Common.one_le_mul _ _ hq hu)
        (le_congr (mul_zero _).eqSymm (.eqRefl _) (zero_le _))
    ipra_derive [hq, hu, e := source.1 hp, h := image.interval pos]
    have value := (multiply_rationalEq_congr (rationalEq_refl (fraction one q)) e).eqTrans
      ((fraction_multiply one q one u hq hu).eqTrans (fraction_congr (one_mul one) (.eqRefl _)))
    exact rationalLE_congr (.eqRefl _) value.eqSymm h.andE₂
  · ipra_derive [ea := source.2 hp, eb := image.2 (fun h => hp h.1)]
    exact rationalLE_congr (.eqRefl _) (multiply_eq_zero_right ea).eqSymm (eq_le eb)

#print axioms mask_mul_le

end LeanProofs.IPRA.Analysis.BinaryDamping
