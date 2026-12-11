import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianAdjacentOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenGaussianMass
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Exact positive rational representatives of the even Gaussian
samples and their descending differences in the original coefficient
sum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenGaussianOrder

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_congr)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positive_congr numerator natural_representation)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical represents_congr represents_rescale positive_product)
open GaussianRationalMetric (qsub qsub_canonical qsub_represents)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalSyntheticDivision (qsub_congr)
open RationalSupMetric (denominatorOf)
open TwistThetaEvenGaussianMass (evenValue)
open TwistThetaGaussianEnvelope (envelope weightDenominator weightNumerator)
open TwistThetaGaussianReadback (weight_readback)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaOriginalGaussian (piClock weightCutoff weight_cutoff_guard weight_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def taylor (A V p z : PTm n) : PTm n :=
  let k := piClock A z p
  scalarSum (radiusPoint (piNumerator k*(A*A)) (piDenominator k*(V*V))) (weightCutoff A z p)

def evenNumerator (A V p z : PTm n) : PTm n := denominatorOf (fstT (taylor A V p z))
def evenDenominator (A V p z : PTm n) : PTm n := numerator (fstT (taylor A V p z))

/-- The original even row has a positive denominator and an exact
rational representation at its own original π clock. -/
theorem even_representation (A V p z : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] le one (evenDenominator A V p z) ⋏
      (evenValue A V p z ≐ radiusPoint (evenNumerator A V p z) (evenDenominator A V p z)) := by
  let k := piClock A z p
  let G := piNumerator k
  let H := piDenominator k
  let K := weightCutoff A z p
  have guard := pi_guard (Γ := Γ) k
  have hK := weight_cutoff_guard (Γ := Γ) A z p
  have env := envelope A V G H zero K hV guard.andE₁ guard.andE₂ (zero_le one) hK
  have num : Γ ⊢[PRAAx] weightNumerator A V G H zero K ≐ evenNumerator A V p z :=
    (congrMul (pw_zero A) (.eqRefl _)).eqTrans (one_mul _)
  have den : Γ ⊢[PRAAx] weightDenominator A V G H zero K ≐ evenDenominator A V p z :=
    (congrMul (pw_zero V) (.eqRefl _)).eqTrans (one_mul _)
  have sample := weight_at A V zero z p hV
  exact .andI (le_congr (.eqRefl _) den env.andE₁) (sample.eqTrans
    ((weight_readback A V G H zero K hV guard.andE₁ guard.andE₂ hK).eqTrans (radius_congr num den)))

/-- An adjacent step of the actual even weights has sorted cross
products, with both observation denominators kept explicit. -/
theorem adjacent_even_order (i U V p z : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (paid : Γ ⊢[PRAAx] le i (unit p)) :
    let A := i*U
    let C := succ i*U
    Γ ⊢[PRAAx] le (evenNumerator C V p z*evenDenominator A V p z)
      (evenNumerator A V p z*evenDenominator C V p z) := by
  intro A C
  let u := taylor A V p z
  let v := taylor C V p z
  let E := evenNumerator A V p z
  let F := evenNumerator C V p z
  have hE := RationalArgmin.denominator_positive (Γ := Γ) (fstT u)
  have hF := RationalArgmin.denominator_positive (Γ := Γ) (fstT v)
  let k := piClock A z p
  let l := piClock C z p
  let B := piDenominator k*(V*V)
  let D := piDenominator l*(V*V)
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos with [hV, (pi_guard (Γ := Γ) k).andE₁] using [B]
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hV, (pi_guard (Γ := Γ) l).andE₁] using [D]
  have up := GaussianPositiveExponentialProduct.positive_scalar_sum _ (weightCutoff A z p)
    (actual_positive_fraction (piNumerator k*(A*A)) B hB)
  have vp := GaussianPositiveExponentialProduct.positive_scalar_sum _ (weightCutoff C z p)
    (actual_positive_fraction (piNumerator l*(C*C)) D hD)
  have ordered := GaussianRationalMetric.comparison_to_cleared _ _ _ _ E F
    (natural_representation _ up.andE₂) (natural_representation _ vp.andE₂)
    (TwistThetaGaussianAdjacentOrder.adjacent_original_denominator_order i U V p z hV paid)
  exact le_congr (.eqRefl _) (mul_comm (evenDenominator C V p z) E) ordered

private theorem positive_radius_difference (A B C D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (ord : Γ ⊢[PRAAx] le (C*B) (A*D)) :
    Γ ⊢[PRAAx] qsub (radiusPoint A B) (radiusPoint C D) ≐ radiusPoint (monus (A*D) (C*B)) (B*D) := by
  let a := radiusPoint A B
  let c := radiusPoint C D
  let x := radiusNumerator A
  let y := radiusNumerator C
  let Z := B*D
  let s := monus (A*D) (C*B)
  let u := ComplexLogarithmRemainder.scale D x
  let v := ComplexLogarithmRemainder.scale B y
  have hZ := positive_product B D hB hD
  have pa := represents_rescale a x B D (radius_represents A B hB)
  have pc := represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (mul_comm D B)
    (represents_rescale c y D B (radius_represents C D hD))
  have rep := qsub_represents a c u v Z hZ pa pc
  have norm : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub u v) (radiusNumerator s) := by
    ipra_gauss_val_eq with [eq_add_of_le ord] using [u, v, x, y, radiusNumerator]
  exact canonical_unique _ _ _ Z (qsub_canonical a c) (ofGaussian_canonical _ _ hZ) hZ
    (represents_congr (.eqRefl _) norm (.eqRefl _) rep) (radius_represents s Z hZ)

/-- The literal adjacent difference of the even observations is positive
and can be used as the radius of a Gaussian Abel row. -/
theorem even_drop_positive (i U V p z : PTm n) (hV : Γ ⊢[PRAAx] le one V) (paid : Γ ⊢[PRAAx] le i (unit p)) :
    Γ ⊢[PRAAx] positive (qsub (evenValue (i*U) V p z) (evenValue (succ i*U) V p z)) := by
  let A := i*U
  let C := succ i*U
  ipra_rcases (even_representation A V p z hV) as ⟨hb, eb⟩
  ipra_rcases (even_representation C V p z hV) as ⟨hd, ed⟩
  have read := (qsub_congr eb ed).eqTrans (positive_radius_difference _ _ _ _ hb hd (adjacent_even_order i U V p z hV paid))
  exact positive_congr read.eqSymm (actual_positive_fraction _ _ (positive_product _ _ hb hd))

#print axioms adjacent_even_order
#print axioms even_drop_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenGaussianOrder
