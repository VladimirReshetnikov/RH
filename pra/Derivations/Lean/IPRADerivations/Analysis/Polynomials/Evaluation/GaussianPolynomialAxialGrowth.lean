import IPRADerivations.Analysis.Geometry.Distances.GaussianAxialEnergy
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPolynomialAxialDefect
import IPRADerivations.Analysis.Optimization.Convexity.Secants.RationalConvexSecants
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.InductTactics

/-! A sufficiently fine square grid has no interior maximum of the
perturbed squared norm of a polynomial. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialAxialGrowth

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (mul scale normSq normSq_scale normSq_mul)
open GaussianArctangentCayleyValues (imaginaryPoint imaginaryCode)
open GaussianAxialEnergy (axialEnergy center_energy parallelogram)
open GaussianCoefficientL1 (coefficientNorm)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_numerator_norm radius_bounded radius_represents)
open GaussianEuclideanDistanceName (fraction)
open GaussianPolynomialAxialDefect (evaluated_axial_defect)
open GaussianPolynomialAxialMean (axialSum rotate)
open GaussianRationalHorner (evaluate qadd qmul represents represents_rescale represents_congr
  qadd_represents qmul_represents ofGaussian_represents)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (qsub qnegative qnormSq bounded qnormSq_represents bounded_to_cleared
  qsub_represents)
open GaussianRationalNaturalScale (natScale natScale_represents)
open GaussianRationalTranslation (translated)
open GaussianRootAlgebra (sub equal_refl)
open RationalArgmin (rationalLE)
open RationalConvexSecants (add_natural_representation multiply_natural_representation compare_same_to_natural)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The score weights the exact polynomial squared norm by F and the
exact positional squared norm by E. -/
def score (C z E F : PTm n) : PTm n :=
  RationalArithmetic.add (RationalConvexSecants.scale F (qnormSq (evaluate C z)))
    (RationalConvexSecants.scale E (qnormSq z))

private theorem score_represents (C z p a E F D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hp : Γ ⊢[PRAAx] represents (evaluate C z) p D)
    (ha : Γ ⊢[PRAAx] represents z a D) :
    Γ ⊢[PRAAx] RationalArithmetic.represents (score C z E F)
      (ZT.ofNat (F*normSq p+E*normSq a)) (D*D) :=
  add_natural_representation _ _ _ _ _ (Common.one_le_mul _ _ hD hD)
    (multiply_natural_representation F _ _ _ (qnormSq_represents _ _ _ hD hp))
    (multiply_natural_representation E _ _ _ (qnormSq_represents _ _ _ hD ha))

private theorem scaled_raw (q M D : PTm n) (h : Γ ⊢[PRAAx] rawDen q*M ≐ D) :
    Γ ⊢[PRAAx] represents q (scale M (rawGaussian q)) D :=
  represents_congr (.eqRefl _) (equal_refl _) h (represents_rescale _ _ _ _ (raw_represents q))

private theorem norm_at_scale (q a N B M D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (same : Γ ⊢[PRAAx] D ≐ B*M)
    (rep : Γ ⊢[PRAAx] represents q a D) (cap : Γ ⊢[PRAAx] bounded q N B) :
    Γ ⊢[PRAAx] le (normSq a) ((N*M)*(N*M)) :=
  Common.mul_cancel_le (Common.one_le_mul _ _ hB hB)
    (le_congr (.eqRefl _) ((congrMul (.eqRefl _) (congrMul same same)).eqTrans (by ipra_ring))
      (bounded_to_cleared q a D N B hD hB rep cap))

private theorem difference_at_scale (q r a b N B M D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (same : Γ ⊢[PRAAx] D ≐ B*M)
    (left : Γ ⊢[PRAAx] represents q a D) (right : Γ ⊢[PRAAx] represents r b D)
    (cap : Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded q r N B) :
    Γ ⊢[PRAAx] le (normSq (sub a b)) ((N*M)*(N*M)) :=
  norm_at_scale (qsub q r) (sub a b) N B M D hB hD same
    (qsub_represents q r a b D hD left right) cap

private theorem negative_step (z w a b D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] represents z a D) (hw : Γ ⊢[PRAAx] represents w b D) :
    Γ ⊢[PRAAx] represents (qadd z (qnegative w)) (sub a b) D := by
  have eq : Γ ⊢[PRAAx] qsub z w ≐ qadd z (qnegative w) := by ipra_gauss_eq
  exact represents_congr eq (equal_refl _) (.eqRefl _) (qsub_represents z w a b D hD hz hw)

private theorem rotated_represents (w a D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hw : Γ ⊢[PRAAx] represents w a D) : Γ ⊢[PRAAx] represents (rotate w) (mul imaginaryCode a) D :=
  represents_congr (.eqRefl _) (equal_refl _) (one_mul D)
    (qmul_represents _ _ _ _ one D (le_refl one) hD (ofGaussian_represents _ _ (le_refl one)) hw)

private theorem rotated_norm (a : PTm n) : Γ ⊢[PRAAx] normSq (mul imaginaryCode a) ≐ normSq a := by
  have i : Γ ⊢[PRAAx] normSq (imaginaryCode : PTm n) ≐ one := by
    ipra_lc [imaginaryCode, ComplexLogarithmRemainder.normSq_code]
  exact (normSq_mul _ _).eqTrans ((congrMul i (.eqRefl _)).eqTrans (one_mul _))

private theorem positional_energy (z w v : PTm n) (same : Γ ⊢[PRAAx] normSq v ≐ normSq w) :
    Γ ⊢[PRAAx] axialEnergy (ComplexLogarithmRemainder.add z w) (sub z w)
      (ComplexLogarithmRemainder.add z v) (sub z v) ≐ num 4*normSq z+num 4*normSq w :=
  (congrAdd (parallelogram z w) (parallelogram z v)).eqTrans
    ((congrAdd (.eqRefl _) (congrMul (.eqRefl _) (congrAdd (.eqRefl _) same))).eqTrans (by ipra_ring))

private theorem force_growth (c r l u v z w t E F A B : PTm n)
    (same : Γ ⊢[PRAAx] normSq t ≐ normSq w)
    (hc : Γ ⊢[PRAAx] le (normSq c) (A*A))
    (he : Γ ⊢[PRAAx] le
      (normSq (sub (scale (num 4) c) (GaussianAxialEnergy.axialSum r l u v))) (B*B))
    (strict : Γ ⊢[PRAAx] lt (F*two*A*B) (num 4*E*normSq w))
    (right : Γ ⊢[PRAAx] le
      (F*normSq r+E*normSq (ComplexLogarithmRemainder.add z w)) (F*normSq c+E*normSq z))
    (left : Γ ⊢[PRAAx] le (F*normSq l+E*normSq (sub z w)) (F*normSq c+E*normSq z))
    (up : Γ ⊢[PRAAx] le
      (F*normSq u+E*normSq (ComplexLogarithmRemainder.add z t)) (F*normSq c+E*normSq z))
    (down : Γ ⊢[PRAAx] le (F*normSq v+E*normSq (sub z t)) (F*normSq c+E*normSq z)) :
    Γ ⊢[PRAAx] Fm.bot := by
  have energy := center_energy c r l u v A B one
    (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm hc)
    (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm he)
  have total := add_le_add₂ (add_le_add₂ right left) (add_le_add₂ up down)
  have geometry := positional_energy z w t same
  have folded : Γ ⊢[PRAAx] le (F*axialEnergy r l u v+E*(num 4*normSq z+num 4*normSq w))
      (num 4*(F*normSq c+E*normSq z)) := by
    refine le_congr (Prf.eqTrans (t := F*axialEnergy r l u v+E*
      axialEnergy (ComplexLogarithmRemainder.add z w) (sub z w)
        (ComplexLogarithmRemainder.add z t) (sub z t)) ?_ (congrAdd (.eqRefl _) (congrMul (.eqRefl _) geometry)))
      (by ipra_ring) total
    unfold axialEnergy
    ipra_ring
  exact le_lt_absurd _ (show Γ ⊢[PRAAx] le (num 4*E*normSq w) (F*two*A*B) from by
    ipra_le 𝔞 F*sl energy+sl folded) strict

/-- At spacing 1/b, the explicit inequality
(2 F V A < E U B b^2) pays the fourth-order error. The perturbed
score at the center cannot dominate all four actual neighbors. -/
theorem no_axial_maximum (C N z V U A B b E F : PTm n)
    (hlen : Γ ⊢[PRAAx] length C ≐ succ N) (hN : Γ ⊢[PRAAx] le (num 3) N)
    (hU : Γ ⊢[PRAAx] le one U) (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b)
    (hValue : Γ ⊢[PRAAx] bounded (evaluate C z) V U)
    (hCoef : Γ ⊢[PRAAx] rationalLE (coefficientNorm (translated C N z)) (fraction A B))
    (hStep : Γ ⊢[PRAAx] lt (two*F*V*A) (E*U*B*(b*b))) :
    let w := radiusPoint one b
    let t := rotate w
    let c := score C z E F
    Γ ⊢[PRAAx] neg (rationalLE (score C (qadd z w) E F) c ⋏
      (rationalLE (score C (qadd z (qnegative w)) E F) c ⋏
      (rationalLE (score C (qadd z t) E F) c ⋏
        rationalLE (score C (qadd z (qnegative t)) E F) c))) := by
  intro w t c
  let p := evaluate C z
  let pr := evaluate C (qadd z w)
  let pl := evaluate C (qadd z (qnegative w))
  let pu := evaluate C (qadd z t)
  let pv := evaluate C (qadd z (qnegative t))
  let e := B*pw b (num 4)
  let G := rawDen p*rawDen pr*rawDen pl*rawDen pu*rawDen pv*rawDen z
  let K := U*e*b
  let D := G*K
  let M := G*(U*e)
  let P := G*(e*b)
  let Q := G*(U*b)
  have hG : Γ ⊢[PRAAx] le one G := by
    ipra_pos with [raw_den_positive p, raw_den_positive pr, raw_den_positive pl,
      raw_den_positive pu, raw_den_positive pv, raw_den_positive z] using [G]
  have he : Γ ⊢[PRAAx] le one e := by ipra_pos with [hB, hb] using [e]
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hG, hU, he, hb] using [D, K]
  have hD₂ := Common.one_le_mul D D hD hD
  have cp := scaled_raw (Γ := Γ) p (rawDen pr*rawDen pl*rawDen pu*rawDen pv*rawDen z*K) D
    (by unfold D G; ipra_ring)
  have cr := scaled_raw (Γ := Γ) pr (rawDen p*rawDen pl*rawDen pu*rawDen pv*rawDen z*K) D
    (by unfold D G; ipra_ring)
  have cl := scaled_raw (Γ := Γ) pl (rawDen p*rawDen pr*rawDen pu*rawDen pv*rawDen z*K) D
    (by unfold D G; ipra_ring)
  have cu := scaled_raw (Γ := Γ) pu (rawDen p*rawDen pr*rawDen pl*rawDen pv*rawDen z*K) D
    (by unfold D G; ipra_ring)
  have cv := scaled_raw (Γ := Γ) pv (rawDen p*rawDen pr*rawDen pl*rawDen pu*rawDen z*K) D
    (by unfold D G; ipra_ring)
  have cz := scaled_raw (Γ := Γ) z (rawDen p*rawDen pr*rawDen pl*rawDen pu*rawDen pv*K) D
    (by unfold D G; ipra_ring)
  let v := scale M (radiusNumerator one)
  have cw : Γ ⊢[PRAAx] represents w v D :=
    represents_congr (.eqRefl _) (equal_refl _) (by unfold D K M; ipra_ring)
      (represents_rescale _ _ _ _ (radius_represents one b hb))
  have ct := rotated_represents w v D hD cw
  have vals := qadd_represents _ _ _ _ _ hD
    (qadd_represents _ _ _ _ _ hD cr cl) (qadd_represents _ _ _ _ _ hD cu cv)
  have center := natScale_represents (num 4) _ _ _ hD cp
  have radius := evaluated_axial_defect C N z w A B one b hlen hN hB hb hb hCoef (radius_bounded one b hb)
  have small := GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (.eqRefl _)
    ((congrMul (.eqRefl _) (GaussianPolynomialPerturbation.one_power (num 4))).eqTrans (Common.mul_one_right _))
    (.eqRefl _) radius
  have reverse := GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ he small
  have cap := norm_at_scale _ _ V U P D hU hD (by unfold D K P; ipra_ring) cp hValue
  have err := difference_at_scale _ _ _ _ (num 4*A) e Q D he hD
    (by unfold D K Q; ipra_ring) center vals reverse
  have vnorm : Γ ⊢[PRAAx] normSq v ≐ M*M :=
    (normSq_scale _ _).eqTrans (congrMul (.eqRefl _) ((radius_numerator_norm one).eqTrans (one_mul one)))
      |>.eqTrans (Common.mul_one_right _)
  let factor := num 4*U*e*(b*b)*(G*G)
  have positive : Γ ⊢[PRAAx] le one factor := by ipra_pos with [hU, he, hb, hG] using [factor]
  have rhs : Γ ⊢[PRAAx] (E*U*B*(b*b))*factor ≐ num 4*E*(M*M) := by
    unfold factor M e
    ipra_pow_eq
  have strict : Γ ⊢[PRAAx] lt (F*two*(V*P)*(num 4*A*Q)) (num 4*E*normSq v) :=
    lt_congr (by unfold P Q factor; ipra_ring)
      (rhs.eqTrans (congrMul (.eqRefl _) vnorm.eqSymm)) (Order.mul_lt_mul_right positive hStep)
  have z₀ := score_represents C z _ _ E F D hD cp cz
  have zr := score_represents C (qadd z w) _ _ E F D hD cr (qadd_represents _ _ _ _ _ hD cz cw)
  have zl := score_represents C (qadd z (qnegative w)) _ _ E F D hD cl (negative_step _ _ _ _ D hD cz cw)
  have zu := score_represents C (qadd z t) _ _ E F D hD cu (qadd_represents _ _ _ _ _ hD cz ct)
  have zv := score_represents C (qadd z (qnegative t)) _ _ E F D hD cv (negative_step _ _ _ _ D hD cz ct)
  ipra_enter [maximum] with [cap, err, strict, hD₂, z₀, zr, zl, zu, zv]
  ipra_rcases maximum as ⟨right, left, up, down⟩
  exact force_growth _ _ _ _ _ _ v (mul imaginaryCode v) E F (V*P) (num 4*A*Q)
    (rotated_norm v) cap err strict
    (compare_same_to_natural _ _ _ _ _ hD₂ zr z₀ right) (compare_same_to_natural _ _ _ _ _ hD₂ zl z₀ left)
    (compare_same_to_natural _ _ _ _ _ hD₂ zu z₀ up) (compare_same_to_natural _ _ _ _ _ hD₂ zv z₀ down)

/-- Some axial neighbor strictly improves the perturbed squared norm
at the explicit grid resolution. -/
theorem improving_neighbor (C N z V U A B b E F : PTm n)
    (hlen : Γ ⊢[PRAAx] length C ≐ succ N) (hN : Γ ⊢[PRAAx] le (num 3) N)
    (hU : Γ ⊢[PRAAx] le one U) (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b)
    (hValue : Γ ⊢[PRAAx] bounded (evaluate C z) V U)
    (hCoef : Γ ⊢[PRAAx] rationalLE (coefficientNorm (translated C N z)) (fraction A B))
    (hStep : Γ ⊢[PRAAx] lt (two*F*V*A) (E*U*B*(b*b))) :
    let w := radiusPoint one b
    let t := rotate w
    let c := score C z E F
    Γ ⊢[PRAAx] neg (rationalLE (score C (qadd z w) E F) c) ⋎
      (neg (rationalLE (score C (qadd z (qnegative w)) E F) c) ⋎
      (neg (rationalLE (score C (qadd z t) E F) c) ⋎
        neg (rationalLE (score C (qadd z (qnegative t)) E F) c))) := by
  intro w t c
  let R := rationalLE (score C (qadd z w) E F) c
  let L := rationalLE (score C (qadd z (qnegative w)) E F) c
  let T := rationalLE (score C (qadd z t) E F) c
  let B₀ := rationalLE (score C (qadd z (qnegative t)) E F) c
  have none : Γ ⊢[PRAAx] neg (R ⋏ (L ⋏ (T ⋏ B₀))) :=
    no_axial_maximum C N z V U A B b E F hlen hN hU hB hb hValue hCoef hStep
  ipra_cases (LogicTactics.qf_em (Γ := Γ) R (by trivial)) as [rt, r] with [none]
  · ipra_cases (LogicTactics.qf_em (Γ := _) L (by trivial)) as [lt, l] with [none, rt]
    · ipra_cases (LogicTactics.qf_em (Γ := _) T (by trivial)) as [ut, u] with [none, rt, lt]
      · refine .orI₂ (.orI₂ (.orI₂ ?_))
        ipra_enter [dn] with [none, rt, lt, ut]
        exact none.impE (.andI rt (.andI lt (.andI ut dn)))
      · exact .orI₂ (.orI₂ (.orI₁ u))
    · exact .orI₂ (.orI₁ l)
  · exact .orI₁ r

/-- Bound the actual perturbed score by the given integer radii. -/
theorem score_upper_of_bounds (C z E F M R : PTm n)
    (hp : Γ ⊢[PRAAx] bounded (evaluate C z) M one)
    (hz : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] rationalLE (score C z E F)
      (GaussianRationalSyntheticBounds.natCode (F*(M*M)+E*(R*R))) := by
  let q := evaluate C z
  let U := rawDen q
  let V := rawDen z
  let D := U*V
  let p := scale V (rawGaussian q)
  let a := scale U (rawGaussian z)
  have hD := Common.one_le_mul (Γ := Γ) U V (raw_den_positive q) (raw_den_positive z)
  have rp : Γ ⊢[PRAAx] represents q p D := scaled_raw q V D (.eqRefl D)
  have ra : Γ ⊢[PRAAx] represents z a D := scaled_raw z U D (mul_comm _ _)
  have cp := bounded_to_cleared q p D M one hD (le_refl one) rp hp
  have ca := bounded_to_cleared z a D R one hD (le_refl one) ra hz
  have paid : Γ ⊢[PRAAx] le (F*normSq p+E*normSq a) ((F*(M*M)+E*(R*R))*(D*D)) := by
    have sum := add_le_add₂ (mul_le_mul_left F cp) (mul_le_mul_left E ca)
    exact le_congr (by ipra_ring) (by ipra_ring) sum
  exact GaussianRationalMetric.comparison_of_cleared _ _ _ _ _ _
    (Common.one_le_mul _ _ hD hD) (le_refl one) (score_represents C z p a E F D hD rp ra)
    (GaussianRationalSyntheticBounds.natCode_represents _)
    (le_congr (one_mul _).eqSymm (.eqRefl _) paid)

/-- A score cap of `F M²` gives the norm bound `M`, with the positive
score multiplier canceled in the object theory. -/
theorem bound_of_score_upper (C z E F M : PTm n)
    (hF : Γ ⊢[PRAAx] le one F)
    (hs : Γ ⊢[PRAAx] rationalLE (score C z E F) (GaussianRationalSyntheticBounds.natCode (F*(M*M)))) :
    Γ ⊢[PRAAx] bounded (evaluate C z) M one := by
  let q := evaluate C z
  let U := rawDen q
  let V := rawDen z
  let D := U*V
  let p := scale V (rawGaussian q)
  let a := scale U (rawGaussian z)
  have hD := Common.one_le_mul (Γ := Γ) U V (raw_den_positive q) (raw_den_positive z)
  have rp : Γ ⊢[PRAAx] represents q p D := scaled_raw q V D (.eqRefl D)
  have ra : Γ ⊢[PRAAx] represents z a D := scaled_raw z U D (mul_comm _ _)
  have cap := GaussianRationalMetric.comparison_to_cleared _ _ _ _ _ _
    (score_represents C z p a E F D hD rp ra) (GaussianRationalSyntheticBounds.natCode_represents _) hs
  have core : Γ ⊢[PRAAx] le (F*normSq p) (F*((M*M)*(D*D))) :=
    le_trans (le_add_right _ _)
      (le_congr (one_mul _) (by ipra_ring) cap)
  exact GaussianRationalMetric.bounded_of_cleared _ _ _ _ _ hD (le_refl one) rp
    (le_congr (by ipra_ring) (.eqRefl _) (Common.mul_cancel_le hF core))

#print axioms score_upper_of_bounds
#print axioms bound_of_score_upper
#print axioms no_axial_maximum
#print axioms improving_neighbor

end LeanProofs.IPRA.Analysis.GaussianPolynomialAxialGrowth
