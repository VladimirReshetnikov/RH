import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEmbeddingStageCap
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicRootSlackProduct

/-! # Sampled embedding values with dyadic slack

The literal evaluation cap and its dyadic slack multiply through the
original product. A fixed integer radius independently bounds the
two embedding matrix products, so paying their norm error does not
increase the required radius at later sample clocks.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicEmbeddingSlackStage

open_ipra
open GaussianCharacteristicRootSlackProduct (product_budget productSlack)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianCoefficientNameBounds (bounded_radius_mono unit subst_unit unit_positive)
open GaussianPolynomialMonicNorm (input)
open GaussianRationalDistanceOrder (distance_radius_mono norm_from_distance_same)
open GaussianRationalFiniteUpperProduct (factorsBounded subst_factorsBounded uniform_product_bound)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalSeparatedDeflation (separation)
open GaussianRationalSlackRemoval (slack)
open GaussianRationalVariableHornerBudget (size denominator denominator_positive)
open GaussianScalarListedDiagonal (listBody)
open GaussianVandermondeSeparationReciprocal (reciprocal_of_separated_roots)
open RationalGaussianEmbedding (embed)
open RationalMonicEmbeddingDiagonal (sampledValues)
open RationalMonicEmbeddingNormResidual (norm_against_sampled_embedding_product)
open RationalMonicEmbeddingProductCaps (all_product_caps)
open RationalMonicEmbeddingStageCap (correctionList sampleError)
open RationalMonicEmbeddingUniformResidual (rootRows)
open RationalMonicScalarNorm (norm)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "length" => Foundations.SequenceComposition.length

private theorem fixed_integer_cap (L m U V K t : PTm n)
    (hV : Γ ⊢[PRAAx] le one V)
    (rows : Γ ⊢[PRAAx] factorsBounded listBody m L (U*unit t+K*V) (V*unit t)) :
    Γ ⊢[PRAAx] factorsBounded listBody m L (U+K*V) one := by
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let Δ := lt (var 0) (sh m) :: Γ.map Fm.shift
  let u := sh U
  let v := sh V
  let k := sh K
  let P := unit (sh t)
  let q := inst2 listBody (var 0) (sh L)
  have vr : Δ ⊢[PRAAx] le one v := (Order.shift_one_le hV).wk
  have pr := unit_positive (Γ := Δ) (sh t)
  have den : Δ ⊢[PRAAx] le one (v*P) := positive_product _ _ vr pr
  have old : Δ ⊢[PRAAx] factorsBounded listBody (sh m) (sh L) (u*P+k*v) (v*P) := by
    simpa only [Δ, sh, u, v, k, P, Syn.shift, Fm.shift, subst_factorsBounded, subst_unit, PTm.subst_mul, PTm.subst_add]
      using rows.shift.wk
  have rule : Δ ⊢[PRAAx] lt (var 0) (sh m) ⟶ bounded q (u*P+k*v) (v*P) := by
    simpa only [q, factorsBounded, Fm.subst_imp, subst_lt, GaussianRationalMetric.subst_bounded,
      subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using old.allE (var 0)
  have major : Δ ⊢[PRAAx] le ((u*P+k*v)*one) ((u+k*v)*(v*P)) := by
    let value (w : PTm (n+1)) := Groth.ι (Q.mk Δ w)
    ipra_le (value u*value P)*sl vr+(value k*value v)*sl den
  simpa only [Δ, sh, u, v, k, q, Syn.shift, PTm.subst_succ, PTm.subst_zero, PTm.subst_mul, PTm.subst_add] using
    bounded_radius_mono _ _ _ _ _ den (le_refl one) major (rule.impE Prf.hyp0)

/-- The original norm cap keeps the exact rational exponent budget and
pays the error on the actual embedding values at the same clock. -/
theorem norm_slack_of_approximate_values (F G m L R A B U V J K E t : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hs : Γ ⊢[PRAAx] length L ≐ m)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V) (hJ : Γ ⊢[PRAAx] le one J)
    (roots : Γ ⊢[PRAAx] rootRows F m L R A B) (pairwise : Γ ⊢[PRAAx] separation L J)
    (values : Γ ⊢[PRAAx] factorsBounded listBody m (sampledValues G m L) (U*unit t+K*V) (V*unit t))
    (pay : Γ ⊢[PRAAx] le (sampleError F G m R A (U+K*V) J*unit t) (E*(B*denominator (correctionList F G m)))) :
    Γ ⊢[PRAAx] slack (embed (norm F G m)) (pw U m) (pw V m) (E+productSlack U V K m) t := by
  let C := correctionList F G m
  let D := B*denominator C
  let W := U+K*V
  let Bm := W*pw R m+A*size C R m
  let P := sampleError F G m R A W J
  let X := embed (norm F G m)
  let Y := GaussianRationalFiniteProduct.qprod listBody m (sampledValues G m L)
  let H := unit t
  let Vc := pw V m
  let Uc := pw U m
  let Kc := productSlack U V K m
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hB (denominator_positive C)
  have hH := unit_positive (Γ := Γ) t
  have hVc : Γ ⊢[PRAAx] le one Vc := pw_one_le hV m
  have common := positive_product _ _ hVc hH
  have fixed := fixed_integer_cap (sampledValues G m L) m U V K t hV values
  have caps := all_product_caps F G m L R A B W one h hs hR hB (le_refl one) roots fixed
  have reciprocal := reciprocal_of_separated_roots L m J hs hJ pairwise
  have near := norm_against_sampled_embedding_product F G m L R A B Bm (pw (pw J m) m)
    h hs hR hB roots reciprocal caps.andE₁ caps.andE₂
  have payment : Γ ⊢[PRAAx] le (P*H) (E*D) := pay
  have paid : Γ ⊢[PRAAx] le (P*(Vc*H)) ((E*Vc)*D) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left Vc payment)
  have fit := distance_radius_mono X Y P D (E*Vc) (Vc*H) hD common paid near
  have hSampleDen : Γ ⊢[PRAAx] le one (V*H) := positive_product _ _ hV hH
  have pointwise := uniform_product_bound listBody m (sampledValues G m L) (U*H+K*V) (V*H) hSampleDen values
  have productCap : Γ ⊢[PRAAx] bounded Y (Uc*H+Kc*Vc) (Vc*H) :=
    bounded_radius_mono _ _ _ _ _ (pw_one_le hSampleDen m) common (product_budget U V K H m hV hH) pointwise
  change Γ ⊢[PRAAx] bounded X (Uc*H+(E+Kc)*Vc) (Vc*H)
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (norm_from_distance_same common fit productCap)

end LeanProofs.IPRA.Analysis.RationalMonicEmbeddingSlackStage
