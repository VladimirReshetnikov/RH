import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder
import IPRADerivations.Core.BindTactic

/-! # Summing a rational bound with a common fractional scale

The two families may use independent parameters. Only the scale has
to be nonnegative when an upper bound for the second sum is applied. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order subst_fraction)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive subst_rationalLE)
open RationalArithmetic (multiply multiply_monotone)
open RationalNonnegativePowers (fraction_multiply fraction_congr)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_le_scaled (F G : PTm 2) (J y z c : PTm n)
    (point : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      rationalLE (inst2 F (var 0) (Syn.shift y))
        (multiply (Syn.shift c) (inst2 G (var 0) (Syn.shift z))))) :
    Γ ⊢[PRAAx] rationalLE (sum F J y) (multiply c (sum G J z)) := by
  refine rationalLE_congr (.eqRefl _) (sum_homogeneous G J c z)
    (sum_monotone F (scaledBody G) J y (pairT c z) ?_)
  unfold termwiseLE
  ipra_bind i hi shifting [c,z] using [subst_rationalLE,subst_term,subst_pairT]
  exact rationalLE_congr (.eqRefl _) (scaled_term G i c' z').eqSymm (point.allOpen.wk.impE hi)

theorem fraction_reciprocal_bound (P : PTm n) {D q : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rationalLE (fraction P (D*q)) (multiply (fraction P D) (fraction one q)) :=
  rationalLE_congr ((fraction_multiply P D one q hD hq).eqTrans
    (fraction_congr (Common.mul_one_right _) (.eqRefl _))) (.eqRefl _) (reflexive _)

theorem sum_le_fraction (F G : PTm 2) (J y z P D U : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (point : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      rationalLE (inst2 F (var 0) (Syn.shift y))
        (multiply (fraction (Syn.shift P) (Syn.shift D)) (inst2 G (var 0) (Syn.shift z)))))
    (majorant : Γ ⊢[PRAAx] rationalLE (sum G J z) (fraction U one)) :
    Γ ⊢[PRAAx] rationalLE (sum F J y) (fraction (P*U) D) := by
  have nonneg := fraction_order zero one P D (le_refl _) hD
    (le_congr (mul_zero D).eqSymm (.eqRefl _) (zero_le _))
  refine transitive (sum_le_scaled F G J y z (fraction P D) ?_) ?_
  · simpa only [Syn.shift,subst_fraction] using point
  · exact rationalLE_congr (.eqRefl _)
      ((fraction_multiply P D U one hD (le_refl _)).eqTrans (fraction_congr (.eqRefl _) (Common.mul_one_right D)))
      (multiply_monotone _ _ _ (nonneg_num_of_rationalLE_zero nonneg) majorant)

#print axioms sum_le_scaled
#print axioms fraction_reciprocal_bound
#print axioms sum_le_fraction

end LeanProofs.IPRA.Analysis.RationalFiniteSum
