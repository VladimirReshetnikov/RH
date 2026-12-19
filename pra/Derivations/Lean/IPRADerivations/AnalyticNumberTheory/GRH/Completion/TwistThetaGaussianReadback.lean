import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianEnvelope
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Identify the natural-magnitude encoding with the literal finite Gaussian weight. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianReadback

open_ipra
open LeanProofs.IPRA.Analysis
open TwistThetaGaussianEnvelope (envelope weightNumerator weightDenominator)
open GaussianPositiveExponentialTermBound (actual_positive_fraction original_monomial_lower)
open GaussianPositiveExponentialProduct (positive_scalar_sum)
open GaussianRationalPolynomialExponential (scalarSum scalarBody)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_multiply radius_power)
open GaussianPositiveRealArithmetic (numerator natural_representation)
open GaussianRationalHorner (qmul canonical_unique ofGaussian_canonical positive_product represents_congr)
open GaussianRationalSyntheticDivision (qmul_congr qone qone_canonical)
open GaussianRationalReciprocal (power reciprocal reciprocal_canonical qone_represents_scaled)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open RationalGaussianEmbedding (axis_roundtrip embed_from_representation)
open RationalSupMetric (denominatorOf)
open GaussianRationalLowerBounds (lower lower_congr reciprocal_identity_of_lower)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The degree-j theta monomial divided by the actual finite positive Taylor sum. -/
abbrev literalWeight (A B U V j K : PTm n) : PTm n :=
  qmul (power (radiusPoint A B) j)
    (reciprocal (scalarSum (radiusPoint (U*(A*A)) (V*(B*B))) K))

private theorem radius_diagonal (E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] radiusPoint E E ≐ qone := by
  apply canonical_unique _ _ (radiusNumerator E) E (ofGaussian_canonical _ _ hE) qone_canonical hE
    (radius_represents E E hE)
  apply represents_congr (.eqRefl _) _ (.eqRefl _) (qone_represents_scaled E)
  ipra_gauss_val_eq using [radiusNumerator]

private theorem taylor_as_radius (a b K : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    let s := scalarSum (radiusPoint a b) K
    Γ ⊢[PRAAx] s ≐ radiusPoint (numerator (fstT s)) (denominatorOf (fstT s)) := by
  intro s
  let N := numerator (fstT s)
  let D := denominatorOf (fstT s)
  have hD := RationalArgmin.denominator_positive (Γ := Γ) (fstT s)
  have hs := positive_scalar_sum _ K (actual_positive_fraction a b hb)
  have can := GaussianRationalFiniteSum.sum_canonical (Γ := Γ) scalarBody (succ K) (radiusPoint a b)
  have axis := (GaussianTranslatedNonconstant.recode_eq s can).eqSymm.eqTrans (axis_roundtrip s hs.andE₁)
  have rep := represents_congr axis.eqSymm (GaussianRootAlgebra.equal_refl _) (.eqRefl _)
    (embed_from_representation _ _ _ (natural_representation _ hs.andE₂))
  exact canonical_unique s (radiusPoint N D) (radiusNumerator N) D can
    (ofGaussian_canonical _ _ hD) hD rep (radius_represents N D hD)

private theorem taylor_reciprocal (a b K : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    let s := scalarSum (radiusPoint a b) K
    (Γ ⊢[PRAAx] le one (numerator (fstT s))) →
    (Γ ⊢[PRAAx] reciprocal s ≐ radiusPoint (denominatorOf (fstT s)) (numerator (fstT s))) := by
  intro s hN
  let N := numerator (fstT s)
  let D := denominatorOf (fstT s)
  let v := radiusPoint D N
  have hD := RationalArgmin.denominator_positive (Γ := Γ) (fstT s)
  have product : Γ ⊢[PRAAx] qmul v s ≐ qone := by
    refine (qmul_congr (.eqRefl v) (taylor_as_radius a b K hb)).eqTrans ?_
    refine (radius_multiply D N N D hN hD).eqTrans ?_
    exact (GaussianDominantPairAlgebra.radius_congr (mul_comm D N) (.eqRefl (N*D))).eqTrans
      (radius_diagonal (N*D) (positive_product N D hN hD))
  have factAtZero : Γ ⊢[PRAAx] fact zero*pw b zero ≐ one := by
    ipra_rw [fact_zero, pw_zero, one_mul]
  have low : Γ ⊢[PRAAx] lower s one one :=
    lower_congr (.eqRefl s) (pw_zero a) factAtZero (original_monomial_lower a b zero K hb (zero_le K))
  have reciprocalProduct := reciprocal_identity_of_lower s one one (le_refl one) (le_refl one) low
  have rhs : Γ ⊢[PRAAx] qmul v (qmul s (reciprocal s)) ≐ reciprocal s :=
    (qmul_associative v s (reciprocal s)).eqSymm.eqTrans
      ((qmul_congr product (.eqRefl _)).eqTrans
        ((qmul_commutative qone _).eqTrans (qmul_one_right _ (reciprocal_canonical s))))
  exact ((qmul_one_right v (ofGaussian_canonical _ _ hN)).eqSymm.eqTrans
    ((qmul_congr (.eqRefl v) reciprocalProduct.eqSymm).eqTrans rhs)).eqSymm

/-- The two natural numbers in the envelope give exactly the literal quotient. -/
theorem weight_readback (A B U V j K : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hV : Γ ⊢[PRAAx] le one V) (hc : Γ ⊢[PRAAx] le (two*V) U) (hK : Γ ⊢[PRAAx] le two K) :
    Γ ⊢[PRAAx] literalWeight A B U V j K ≐
      radiusPoint (weightNumerator A B U V j K) (weightDenominator A B U V j K) := by
  let a := U*(A*A)
  let b := V*(B*B)
  let s := scalarSum (radiusPoint a b) K
  let N := numerator (fstT s)
  let D := denominatorOf (fstT s)
  have hb := positive_product V (B*B) hV (positive_product B B hB hB)
  have denominator := (envelope A B U V zero K hB hV hc (zero_le one) hK).andE₁
  dsimp only [weightDenominator] at denominator
  ipra_rw [pw_zero B, one_mul N] at denominator
  exact (qmul_congr (radius_power A B j hB) (taylor_reciprocal a b K hb denominator)).eqTrans
    (radius_multiply (pw A j) (pw B j) D N (pw_one_le hB j) denominator)

#print axioms weight_readback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianReadback
