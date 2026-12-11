import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalSumMajorant

/-! A nonnegative kernel weights the local error by its actual mass.
The uniform error contributes only where the kernel is small. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalKernelMajorant

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_numerator_norm)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianPositiveRealArithmetic (sign numerator natural_representation sign_multiply)
open GaussianRationalHorner (qadd qmul qzero positive_product qmul_canonical)
open GaussianRationalMetric (bounded bounded_of_same_denominator comparison_to_cleared)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalSumMajorant (majorized fraction_majorized majorized_congr majorized_multiply majorized_add)
open GaussianRationalSyntheticDivision (qzero_add)
open GaussianReciprocalHorner (qadd_zero_right)
open RationalArgmin (rationalLE denominator_positive)
open RationalArithmetic (add multiply)
open RationalGaussianEmbedding (embed embed_from_representation)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem embed_majorized (w : PTm n) (hw : Γ ⊢[PRAAx] sign w) : Γ ⊢[PRAAx] majorized (embed w) w := by
  let A := numerator w
  let D := denominatorOf w
  have rep := embed_from_representation (Γ := Γ) w (ZT.ofNat A) D (natural_representation w hw)
  exact .andI hw (bounded_of_same_denominator (denominator_positive w) rep
    (le_congr (radius_numerator_norm A).eqSymm (.eqRefl _) (le_refl _)))

private theorem zero_majorized (w : PTm n) (hw : Γ ⊢[PRAAx] sign w) : Γ ⊢[PRAAx] majorized qzero w :=
  .andI hw (bounded_radius_mono _ _ _ _ _ (le_refl one) (denominator_positive w)
    (by ipra_le 𝔞 (numerator w)) MetricTactics.bounded_qzero)

private theorem fraction_sign (A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] sign (fraction A D) :=
  GaussianRationalL1.nonnegative_of_representation _ _ _ hD (fraction_represents A D hD)

theorem embed_bound_of_le (w A D : PTm n) (hw : Γ ⊢[PRAAx] sign w) (hD : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] rationalLE w (fraction A D)) : Γ ⊢[PRAAx] bounded (embed w) A D := by
  have clear := comparison_to_cleared w (fraction A D) (numerator w) A (denominatorOf w) D
    (natural_representation w hw) (fraction_represents A D hD) cap
  exact bounded_radius_mono _ _ _ _ _ (denominator_positive w) hD (le_congr (mul_comm _ _) (.eqRefl _) clear) (embed_majorized w hw).andE₂

/-- The weighted error is controlled by the local error times the
actual weight plus one uniform allowance for the far part. -/
theorem kernel_row_majorant (w v E B A D F N : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hN : Γ ⊢[PRAAx] le one N)
    (hw : Γ ⊢[PRAAx] sign w) (uniform : Γ ⊢[PRAAx] bounded v A D)
    (small : Γ ⊢[PRAAx] bounded v E B ⋎ rationalLE w (fraction F N)) :
    Γ ⊢[PRAAx] majorized (qmul (embed w) v)
      (add (multiply w (fraction E B)) (fraction (F*A) (N*D))) := by
  let x := qmul (embed w) v
  let α := multiply w (fraction E B)
  let β := fraction (F*A) (N*D)
  have hND := positive_product (Γ := Γ) N D hN hD
  have canonical := qmul_canonical (Γ := Γ) (embed w) v
  ipra_rcases small as near | far with [hB, hD, hN, hw, uniform, hND, canonical]
  · have first := majorized_multiply (embed w) v w (fraction E B) (embed_majorized w hw)
      (fraction_majorized v E B hB near)
    have second := zero_majorized β (fraction_sign (F*A) (N*D) hND)
    exact majorized_congr (qadd_zero_right x canonical) (.eqRefl _) (majorized_add x qzero α β first second)
  · have first := zero_majorized α (sign_multiply w (fraction E B) hw (fraction_sign E B hB))
    have size := bounded_product (embed w) v F N A D hN hD (embed_bound_of_le w F N hw hN far) uniform
    have second := fraction_majorized x (F*A) (N*D) hND size
    exact majorized_congr (qzero_add x canonical) (.eqRefl _) (majorized_add qzero x α β first second)

#print axioms kernel_row_majorant

end LeanProofs.IPRA.Analysis.GaussianRationalKernelMajorant
