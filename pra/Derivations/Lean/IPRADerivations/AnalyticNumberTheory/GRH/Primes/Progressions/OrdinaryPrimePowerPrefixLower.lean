import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerExpRatio
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawWeightDefect
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealLeftWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawPoleSample
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalRegularizedBandSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! Unconditional low-ordinate lower bound (`|rawCorrected| ≥ 1/32`) at modulus `1` for
`\|γ\| ≤ 1/16` (`16 * ad tpos tneg ≤ den`) and `1/2 ≤ a/b ≤ 2` (`b ≤ 2*a`, `a ≤ 2*b`).
Combines `PrincipalMeanFreePrefix` (modulus `1` equals `baseRegularized`), `sharp_ratio_error`
(`ExpRatio`), `PrincipalRealLeftWeight` (`1/√k` vs `1/k` Case 1 telescoping), and
`RawCharacterRightStripTail.power_weight` (Case 2 telescoping), finishing via
`GaussianRationalLowerWithError.lower_after_error`. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (add mul normSq normSq_eval oneCode scale)
open ComplexQuarticVariation (weight weight_bound weightedPhase weighted_phase_bound)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_represents radius_one)
open GaussianExponentialReference (unit_monotone)
open GaussianNameArithmetic (multiplyModulus)
open GaussianNameBounds (U sample_bound)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianNameRingLaws (multiply_sample_error)
open GaussianPolynomialPerturbation (power_positive)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_radius_mono_same distance_symmetric
   distance_triangle_same)
open GaussianRationalHorner
  (canonical ofGaussian_canonical ofGaussian_represents positive_product qadd qmul qzero
   qmul_canonical qadd_canonical canonical_unique represents represents_congr
   qadd_represents qmul_represents subst_qadd)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded bounded_of_cleared bounded_to_cleared distanceBounded qsub qsub_represents)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision
  (qadd_congr qmul_congr qone qone_canonical qzero_canonical qmul_zero_right
   qadd_sub_cancel rescale_to subst_qone)
open GaussianReciprocalHorner (qadd_zero_right qmul_one_right)
open GaussianRootAlgebra (re_add im_add re_scale im_scale re_sub im_sub re_one im_one sub)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalMeanFreePrefix (baseRegularized centeredHead plainHead regularizingFactor regularized_split centered_modulus_one)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalRawWeightDefect (observationCost raw_against_weight_name sampleCost)
open PrincipalRegularizedBandSchedule (subst_coordinate subst_rawClock subst_sampleCost)
open PrincipalTaylorPoleCorrection (mean)
open PrincipalTaylorSharedObservation (rawCorrected)
open PrincipalWeightRatioName (ratioData ratioExponentData ratioExponentF ratioF ratio_exponent_regular weight_name_restore)
open PrincipalZetaBoundaryBand (subst_baseRegularized subst_regularizingFactor)
open PrincipalZetaBoundaryCell (adjacent_bound firstOrderRatio)
open RawCharacterNamedAnchorExponential (anchor_factorization data nameF name_regular)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterRightStripTail (phase_bound power_weight weighted_phase_of_weight)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Modulus-one identities and coordinate norm bounds -/

def ad (x y : PTm n) : PTm n := monus x y + monus y x
ipra_subst ad

private theorem totientT_one : Γ ⊢[PRAAx] RawExponentTableProgram.totientT (one : PTm n) ≐ one := by
  let body : PTm 2 := eqb (gcd (var 0 : PTm 2) (var 1)) one
  have h1 : Γ ⊢[PRAAx] (one : PTm n) ≐ succ (pred one) := Common.succ_pos _
  have g := LeanProofs.IPRA.AnalyticNumberTheory.Order.gcd_pos_right (a := zero) h1
  have hg := DiophantineNumberTheory.Coprime.eq_one_of_dvd_one g (Prf.andE₂ (gcd_dvd_at g))
  have step := sum_succ' (Γ := Γ) body zero one
  have z0 := sum_zero (Γ := Γ) body one
  have hsub : inst2 body zero one = eqb (gcd (zero : PTm n) one) one := by
    simp only [body, inst2, subst_eqb, subst_ex2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one]
  have hbody : Γ ⊢[PRAAx] inst2 body zero one ≐ one := by
    rw [hsub]
    exact eqb_of_eq hg
  exact (by simp only [RawExponentTableProgram.totientT, body, one]; exact .eqRefl _ :
      Γ ⊢[PRAAx] RawExponentTableProgram.totientT (one : PTm n) ≐ ap2 (sumF body) (succ zero) one).eqTrans
    (step.eqTrans ((congrAdd z0 hbody).eqTrans (zero_add _)))

theorem mean_one_eq : Γ ⊢[PRAAx] mean (one : PTm n) ≐ qone :=
  (GaussianDominantPairAlgebra.radius_congr totientT_one (.eqRefl one)).eqTrans radius_one

theorem rawCorrected_modulus_one (N K p a b tp tn den A z : PTm n) :
    Γ ⊢[PRAAx] rawCorrected N one K p a b tp tn den A z ≐ baseRegularized N K p a b tp tn den A z := by
  have h1 : Γ ⊢[PRAAx] (one : PTm n) ≐ succ (pred one) := Common.succ_pos _
  have hsplit := regularized_split one N K p a b tp tn den A z h1
  have hc := centered_modulus_one (Γ := Γ) N K p a b tp tn den
  have hzero : Γ ⊢[PRAAx] qmul (regularizingFactor A z) (centeredHead N one K p a b tp tn den) ≐ qzero :=
    (qmul_congr (.eqRefl _) hc).eqTrans (qmul_zero_right _)
  have hbase : Γ ⊢[PRAAx] qmul (mean one) (baseRegularized N K p a b tp tn den A z) ≐
      baseRegularized N K p a b tp tn den A z :=
    (qmul_congr mean_one_eq (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right _ (qadd_canonical _ _)))
  exact hsplit.eqTrans ((qadd_congr hzero hbase).eqTrans
    ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans (qadd_zero_right _ (qadd_canonical _ _))))

theorem baseRegularized_one (K p a b tp tn den A z : PTm n)
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tp tn den) :
    Γ ⊢[PRAAx] baseRegularized one K p a b tp tn den A z ≐ coordinate a b tp tn den := by
  have hp1_entry : Γ ⊢[PRAAx] inst2 ComplexQuarticAbel.phaseBody zero
      (ComplexQuarticEvaluator.data K p zero a b tp tn den) ≐ qone :=
    (ComplexQuarticShellTail.phase_at zero K p zero a b tp tn den).eqTrans
      (ChangedLevelPrimeIdentity.weighted_phase_one K p a b tp tn den)
  have hplain : Γ ⊢[PRAAx] plainHead one K p a b tp tn den ≐ qone :=
    GaussianRationalFiniteSum.sum_singleton ComplexQuarticAbel.phaseBody
      (ComplexQuarticEvaluator.data K p zero a b tp tn den) hp1_entry (qone_canonical (Γ := Γ))
  have hleft : Γ ⊢[PRAAx] qmul (regularizingFactor A z) (plainHead one K p a b tp tn den) ≐ regularizingFactor A z :=
    (qmul_congr (.eqRefl _) hplain).eqTrans (qmul_one_right _ (qadd_canonical _ _))
  have hright : Γ ⊢[PRAAx] qmul (radiusPoint one one) (weightedPhase K p a b tp tn den one) ≐ qone :=
    (qmul_congr radius_one (ChangedLevelPrimeIdentity.weighted_phase_one K p a b tp tn den)).eqTrans
      ((qmul_commutative qone qone).eqTrans (qmul_one_right _ (qone_canonical (Γ := Γ))))
  exact (qadd_congr hleft hright).eqTrans hz

private theorem baseRegularized_congr (K p a b tp tn den A z : PTm n) {U V : PTm n}
    (h : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] baseRegularized U K p a b tp tn den A z ≐ baseRegularized V K p a b tp tn den A z := by
  ipra_congr (baseRegularized (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) : PTm 10) with [h, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _,
      .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _]

private theorem ad_sq_eq (x y : PTm n) :
    (ZT.toZ Γ ⟨x, y⟩) * (ZT.toZ Γ ⟨x, y⟩) = Groth.ι (IPRA.Q.mk Γ (ad x y)) * Groth.ι (IPRA.Q.mk Γ (ad x y)) := by
  have h : Γ ⊢[PRAAx] x * x + y * y ≐ two * (x * y) + ad x y * ad x y := by
    ipra_cases (le_total x y) as [hxy, hyx]
    · have e1 := natEq (eq_add_of_le hxy)
      have e2 := natEq hxy
      apply deriveNat; unfold ad; ipra_simps; rw [e1, e2]; ring
    · have e1 := natEq (eq_add_of_le hyx)
      have e2 := natEq hyx
      apply deriveNat; unfold ad; ipra_simps; rw [e1, e2]; ring
  have e := natEq h
  rw [toZ_def]
  ipra_simps
  linear_combination e

private theorem coord_gauss_sq (a b tp tn den : PTm n) :
    let g := add (scale den (radiusNumerator a)) (scale b (ComplexPhase.numerator tp tn))
    Γ ⊢[PRAAx] normSq g ≐ a * a * (den * den) + b * b * (ad tp tn * ad tp tn) := by
  intro g
  apply deriveNat
  dsimp only [g]
  rw [ComplexLogarithmRemainder.normSq_eval, re_add, im_add, re_scale, im_scale, re_scale, im_scale]
  simp only [radiusNumerator, ComplexPhase.numerator, ComplexLogarithmRemainder.eval_re_code,
    ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat]
  have e := ad_sq_eq (Γ := Γ) tp tn
  ipra_simps
  linear_combination (Groth.ι (IPRA.Q.mk Γ b) * Groth.ι (IPRA.Q.mk Γ b)) * e

private theorem coord_sub_one_gauss_sq (a b tp tn den : PTm n) :
    let g₁ := sub (add (scale den (radiusNumerator a)) (scale b (ComplexPhase.numerator tp tn))) (scale (b * den) oneCode)
    Γ ⊢[PRAAx] normSq g₁ ≐ ad a b * ad a b * (den * den) + b * b * (ad tp tn * ad tp tn) := by
  intro g₁
  apply deriveNat
  dsimp only [g₁]
  rw [ComplexLogarithmRemainder.normSq_eval, re_sub, im_sub, re_add, im_add, re_scale, im_scale,
    re_scale, im_scale, re_scale, im_scale, re_one, im_one]
  simp only [radiusNumerator, ComplexPhase.numerator, ComplexLogarithmRemainder.eval_re_code,
    ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat]
  have ea := ad_sq_eq (Γ := Γ) a b
  have et := ad_sq_eq (Γ := Γ) tp tn
  rw [toZ_def] at ea
  ipra_simps
  linear_combination (Groth.ι (IPRA.Q.mk Γ den) * Groth.ι (IPRA.Q.mk Γ den)) * ea +
    (Groth.ι (IPRA.Q.mk Γ b) * Groth.ι (IPRA.Q.mk Γ b)) * et

private theorem coord_represents (a b tp tn den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den) :
    let g := add (scale den (radiusNumerator a)) (scale b (ComplexPhase.numerator tp tn))
    Γ ⊢[PRAAx] represents (coordinate a b tp tn den) g (b * den) :=
  GaussianFieldTactics.qadd_represents_cross hb hd (radius_represents a b hb) (ofGaussian_represents _ den hd)

private theorem coord_sub_one_represents (a b tp tn den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den) :
    let g := add (scale den (radiusNumerator a)) (scale b (ComplexPhase.numerator tp tn))
    let g₁ := sub g (scale (b * den) oneCode)
    Γ ⊢[PRAAx] represents (qsub (coordinate a b tp tn den) qone) g₁ (b * den) :=
  GaussianFieldTactics.qsub_represents_one_right (positive_product b den hb hd)
    (coord_represents a b tp tn den hb hd) (ofGaussian_represents oneCode one (le_refl one))

theorem coordinate_lower (a b tp tn den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] lower (coordinate a b tp tn den) a b := by
  let g := add (scale den (radiusNumerator a)) (scale b (ComplexPhase.numerator tp tn))
  have hbd := positive_product b den hb hd
  have hsq := coord_gauss_sq (Γ := Γ) a b tp tn den
  refine lower_from_representation (coordinate a b tp tn den) g (b * den) a b hbd hb
    (coord_represents a b tp tn den hb hd) ?_
  have e : Γ ⊢[PRAAx] le (a * a * (b * den * (b * den)))
      (b * b * (a * a * (den * den) + b * b * (ad tp tn * ad tp tn))) := by
    ipra_le sl (zero_le (b * b * (b * b * (ad tp tn * ad tp tn))))
  exact le_congr (.eqRefl _) (congrMul (.eqRefl (b * b)) hsq.eqSymm) e

private theorem coord_bound_three (a b tp tn den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hhi : Γ ⊢[PRAAx] le a (two * b)) (hgam : Γ ⊢[PRAAx] le (num 16 * ad tp tn) den) :
    Γ ⊢[PRAAx] bounded (coordinate a b tp tn den) (num 3) one := by
  let g := add (scale den (radiusNumerator a)) (scale b (ComplexPhase.numerator tp tn))
  have hbd := positive_product b den hb hd
  have hsq := coord_gauss_sq (Γ := Γ) a b tp tn den
  refine bounded_of_cleared (coordinate a b tp tn den) g (b * den) (num 3) one hbd (le_refl one)
    (coord_represents a b tp tn den hb hd) ?_
  have hgd : Γ ⊢[PRAAx] le (ad tp tn) den := by
    ipra_le sl hgam + 15 * sl (zero_le (ad tp tn))
  have ha2 := mul_le_mul_right (den * den) (AnalyticNumberTheory.PhiLower.le_mul_mono hhi hhi)
  have hg2 := mul_le_mul_left (b * b) (AnalyticNumberTheory.PhiLower.le_mul_mono hgd hgd)
  have hclr : Γ ⊢[PRAAx] le (one * one * (a * a * (den * den) + b * b * (ad tp tn * ad tp tn)))
      (num 3 * num 3 * (b * den * (b * den))) := by
    ipra_le sl ha2 + sl hg2 + 4 * sl (zero_le (b * b)) * sl (zero_le (den * den))
  exact le_congr (congrMul (.eqRefl (one * one)) hsq.eqSymm) (.eqRefl _) hclr

private theorem coord_bounds_case1 (a b tp tn den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hab : Γ ⊢[PRAAx] le a b) (hlo : Γ ⊢[PRAAx] le b (two * a))
    (hgam : Γ ⊢[PRAAx] le (num 16 * ad tp tn) den) :
    Γ ⊢[PRAAx] bounded (coordinate a b tp tn den) (num 17 * a) (num 16 * b) ⋏
      bounded (qsub (coordinate a b tp tn den) qone) (num 17) (num 32) := by
  let g := add (scale den (radiusNumerator a)) (scale b (ComplexPhase.numerator tp tn))
  let g₁ := sub g (scale (b * den) oneCode)
  have hbd := positive_product b den hb hd
  have h16b : Γ ⊢[PRAAx] le one (num 16 * b) :=
    positive_product (num 16) b (Common.one_le_succ (num 15)) hb
  have h32 : Γ ⊢[PRAAx] le one (num 32 : PTm n) := Common.one_le_succ (num 31)
  have hg2 := AnalyticNumberTheory.PhiLower.le_mul_mono hgam hgam
  have hba2 := AnalyticNumberTheory.PhiLower.le_mul_mono hlo hlo
  have bMain : Γ ⊢[PRAAx] bounded (coordinate a b tp tn den) (num 17 * a) (num 16 * b) := by
    refine bounded_of_cleared (coordinate a b tp tn den) g (b * den) (num 17 * a) (num 16 * b)
      hbd h16b (coord_represents a b tp tn den hb hd) ?_
    have hclr : Γ ⊢[PRAAx] le ((num 16 * b) * (num 16 * b) * (a * a * (den * den) + b * b * (ad tp tn * ad tp tn)))
        ((num 17 * a) * (num 17 * a) * (b * den * (b * den))) := by
      ipra_le sl (zero_le (b * b)) * sl (zero_le (b * b)) * sl hg2 +
        sl (zero_le (b * b)) * sl (zero_le (den * den)) * sl hba2 +
        29 * sl (zero_le (b * b)) * sl (zero_le (den * den)) * sl (zero_le (a * a))
    exact le_congr (congrMul (.eqRefl _) (coord_gauss_sq (Γ := Γ) a b tp tn den).eqSymm) (.eqRefl _) hclr
  have bSub : Γ ⊢[PRAAx] bounded (qsub (coordinate a b tp tn den) qone) (num 17) (num 32) := by
    have h2ad : Γ ⊢[PRAAx] le (two * ad a b) b := by
      have e1 := natEq (eq_add_of_le hab)
      have e2 := natEq hab
      have e3 := natEq (eq_add_of_le hlo)
      have h2 : Γ ⊢[PRAAx] le (two * monus b a) b := by
        apply le_of_eq_add (d := monus (two * a) b)
        apply deriveNat
        ipra_simps
        linear_combination 2 * e1 + e3
      apply le_congr ?_ (.eqRefl b) h2
      apply deriveNat
      unfold ad
      ipra_simps
      rw [e2]
      ring
    have had4 := AnalyticNumberTheory.PhiLower.le_mul_mono h2ad h2ad
    refine bounded_of_cleared (qsub (coordinate a b tp tn den) qone) g₁ (b * den) (num 17) (num 32)
      hbd h32 (coord_sub_one_represents a b tp tn den hb hd) ?_
    have hclr : Γ ⊢[PRAAx] le (num 32 * num 32 * (ad a b * ad a b * (den * den) + b * b * (ad tp tn * ad tp tn)))
        (num 17 * num 17 * (b * den * (b * den))) := by
      ipra_le 256 * sl (zero_le (den * den)) * sl had4 +
        4 * sl (zero_le (b * b)) * sl hg2 +
        29 * sl (zero_le (b * b)) * sl (zero_le (den * den))
    exact le_congr (congrMul (.eqRefl _) (coord_sub_one_gauss_sq (Γ := Γ) a b tp tn den).eqSymm) (.eqRefl _) hclr
  exact .andI bMain bSub

private theorem coord_bounds_case2 (a b tp tn den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hba : Γ ⊢[PRAAx] le b a) (hhi : Γ ⊢[PRAAx] le a (two * b))
    (hgam : Γ ⊢[PRAAx] le (num 16 * ad tp tn) den) :
    Γ ⊢[PRAAx] bounded (coordinate a b tp tn den) (num 33 * a) (num 32 * b) ⋏
      bounded (qsub (coordinate a b tp tn den) qone) (num 33) (num 32) := by
  let g := add (scale den (radiusNumerator a)) (scale b (ComplexPhase.numerator tp tn))
  let g₁ := sub g (scale (b * den) oneCode)
  have hbd := positive_product b den hb hd
  have h32b : Γ ⊢[PRAAx] le one (num 32 * b) :=
    positive_product (num 32) b (Common.one_le_succ (num 31)) hb
  have h32 : Γ ⊢[PRAAx] le one (num 32 : PTm n) := Common.one_le_succ (num 31)
  have hg2 := AnalyticNumberTheory.PhiLower.le_mul_mono hgam hgam
  have hba2 := AnalyticNumberTheory.PhiLower.le_mul_mono hba hba
  have bMain : Γ ⊢[PRAAx] bounded (coordinate a b tp tn den) (num 33 * a) (num 32 * b) := by
    refine bounded_of_cleared (coordinate a b tp tn den) g (b * den) (num 33 * a) (num 32 * b)
      hbd h32b (coord_represents a b tp tn den hb hd) ?_
    have hclr : Γ ⊢[PRAAx] le ((num 32 * b) * (num 32 * b) * (a * a * (den * den) + b * b * (ad tp tn * ad tp tn)))
        ((num 33 * a) * (num 33 * a) * (b * den * (b * den))) := by
      ipra_le 4 * sl (zero_le (b * b)) * sl (zero_le (b * b)) * sl hg2 +
        4 * sl (zero_le (b * b)) * sl (zero_le (den * den)) * sl hba2 +
        61 * sl (zero_le (b * b)) * sl (zero_le (den * den)) * sl (zero_le (a * a))
    exact le_congr (congrMul (.eqRefl _) (coord_gauss_sq (Γ := Γ) a b tp tn den).eqSymm) (.eqRefl _) hclr
  have bSub : Γ ⊢[PRAAx] bounded (qsub (coordinate a b tp tn den) qone) (num 33) (num 32) := by
    have hadb : Γ ⊢[PRAAx] le (ad a b) b := by
      have e1 := natEq (eq_add_of_le hba)
      have e2 := natEq hba
      have e3 := natEq (eq_add_of_le hhi)
      apply le_of_eq_add (d := monus (two * b) a)
      apply deriveNat
      unfold ad
      ipra_simps
      linear_combination e1 - e2 + e3
    have hadb2 := AnalyticNumberTheory.PhiLower.le_mul_mono hadb hadb
    refine bounded_of_cleared (qsub (coordinate a b tp tn den) qone) g₁ (b * den) (num 33) (num 32)
      hbd h32 (coord_sub_one_represents a b tp tn den hb hd) ?_
    have hclr : Γ ⊢[PRAAx] le (num 32 * num 32 * (ad a b * ad a b * (den * den) + b * b * (ad tp tn * ad tp tn)))
        (num 33 * num 33 * (b * den * (b * den))) := by
      ipra_le 1024 * sl (zero_le (den * den)) * sl hadb2 +
        4 * sl (zero_le (b * b)) * sl hg2 +
        61 * sl (zero_le (b * b)) * sl (zero_le (den * den))
    exact le_congr (congrMul (.eqRefl _) (coord_sub_one_gauss_sq (Γ := Γ) a b tp tn den).eqSymm) (.eqRefl _) hclr
  exact .andI bMain bSub

/-! ## Section 2: Per-step defect, slack clocks, and adjacent ratio step -/

def stepSlack (k a b tp tn den : PTm n) : PTm n :=
  k * (num 76 + sampleCost k a b tp tn den (num 3))

ipra_subst stepSlack [subst_sampleCost, subst_coordinate]

private def coordPack (a b tp tn den : PTm n) : PTm n :=
  pairT a (pairT b (pairT tp (pairT tn den)))

ipra_subst coordPack [subst_pairT]

private def slackStep : PTm 3 :=
  var 1 + stepSlack (var 0) (fstT (var 2)) (fstT (sndT (var 2)))
    (fstT (sndT (sndT (var 2)))) (fstT (sndT (sndT (sndT (var 2))))) (sndT (sndT (sndT (sndT (var 2)))))

private def slackSumF : PR 2 := rec2 (zero : PTm 1) slackStep

def slackSum (N a b tp tn den : PTm n) : PTm n :=
  ap2 slackSumF N (coordPack a b tp tn den)

ipra_subst slackSum [subst_ap2, subst_coordPack]

def lowOrdinatePhaseClock (N a b tp tn den : PTm n) : PTm n :=
  num 7 + binaryLength (num 64 * b * slackSum N a b tp tn den)

def lowOrdinateWeightClock (N p b : PTm n) : PTm n :=
  rawClock p b + binaryLength (num 128 * N)

theorem slackSum_zero (a b tp tn den : PTm n) : Γ ⊢[PRAAx] slackSum zero a b tp tn den ≐ zero := by
  simpa [slackSum, slackSumF] using rec2_zero (Γ := Γ) zero slackStep (coordPack a b tp tn den)

theorem slackSum_succ (m a b tp tn den : PTm n) :
    Γ ⊢[PRAAx] slackSum (succ m) a b tp tn den ≐ slackSum m a b tp tn den + stepSlack m a b tp tn den := by
  let x := coordPack a b tp tn den
  have hbase : Γ ⊢[PRAAx] slackSum (succ m) a b tp tn den ≐
      slackSum m a b tp tn den +
        stepSlack m (fstT x) (fstT (sndT x)) (fstT (sndT (sndT x)))
          (fstT (sndT (sndT (sndT x)))) (sndT (sndT (sndT (sndT x)))) := by
    simpa only [slackSum, slackSumF, slackStep, PTm.subst_add, subst_stepSlack, subst_fstT,
      subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] using rec2_succ (Γ := Γ) zero slackStep m x
  have hc : Γ ⊢[PRAAx]
      stepSlack m (fstT x) (fstT (sndT x)) (fstT (sndT (sndT x)))
        (fstT (sndT (sndT (sndT x)))) (sndT (sndT (sndT (sndT x)))) ≐
      stepSlack m a b tp tn den := by
    have e1 : Γ ⊢[PRAAx] fstT x ≐ a := fst_pair (Γ := Γ) a (pairT b (pairT tp (pairT tn den)))
    have s1 : Γ ⊢[PRAAx] sndT x ≐ pairT b (pairT tp (pairT tn den)) :=
      snd_pair (Γ := Γ) a (pairT b (pairT tp (pairT tn den)))
    have e2 := (congrFst s1).eqTrans (fst_pair b (pairT tp (pairT tn den)))
    have s2 := (congrSnd s1).eqTrans (snd_pair b (pairT tp (pairT tn den)))
    have e3 := (congrFst s2).eqTrans (fst_pair tp (pairT tn den))
    have s3 := (congrSnd s2).eqTrans (snd_pair tp (pairT tn den))
    have e4 := (congrFst s3).eqTrans (fst_pair tn den)
    have e5 := (congrSnd s3).eqTrans (snd_pair tn den)
    ipra_congr (stepSlack (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl m, e1, e2, e3, e4, e5]
  exact hbase.eqTrans (congrAdd (.eqRefl _) hc)

theorem slackSum_one (a b tp tn den : PTm n) : Γ ⊢[PRAAx] slackSum one a b tp tn den ≐ zero :=
  (slackSum_succ zero a b tp tn den).eqTrans
    ((congrAdd (slackSum_zero a b tp tn den) (zero_mul _)).eqTrans (zero_add zero))

theorem slackSum_two (a b tp tn den : PTm n) :
    Γ ⊢[PRAAx] slackSum two a b tp tn den ≐ stepSlack one a b tp tn den :=
  (slackSum_succ one a b tp tn den).eqTrans
    ((congrAdd (slackSum_one a b tp tn den) (.eqRefl _)).eqTrans (zero_add _))

private theorem phase_clock_extract (N a b tp tn den p : PTm n)
    (hp : Γ ⊢[PRAAx] le (lowOrdinatePhaseClock N a b tp tn den) p) :
    Γ ⊢[PRAAx] le (num 7) p ⋏ le (num 64 * b * slackSum N a b tp tn den) (unit p) := by
  have hp7 : Γ ⊢[PRAAx] le (num 7) p := le_trans (le_add_right (num 7) _) hp
  have hpbl := le_trans (le_add_left _ (num 7)) hp
  have hunit := le_trans (binary_length_correct (Γ := Γ) (num 64 * b * slackSum N a b tp tn den)).andE₁
    (unit_monotone hpbl)
  exact .andI hp7 hunit

private theorem weight_clock_extract (N p b K : PTm n)
    (hK : Γ ⊢[PRAAx] le (lowOrdinateWeightClock N p b) K) :
    Γ ⊢[PRAAx] le (rawClock p b) K ⋏ le (num 128 * N) (unit K) := by
  have hraw : Γ ⊢[PRAAx] le (rawClock p b) K := le_trans (le_add_right (rawClock p b) _) hK
  have hbl := le_trans (le_add_left _ (rawClock p b)) hK
  have hunit := le_trans (binary_length_correct (Γ := Γ) (num 128 * N)).andE₁ (unit_monotone hbl)
  exact .andI hraw hunit

theorem adjacent_step_of_ratio (k K p a b tp tn den A₁ B₁ A₂ B₂ C Q A z : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hb : Γ ⊢[PRAAx] le one b)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (hB₁ : Γ ⊢[PRAAx] le one B₁) (hB₂ : Γ ⊢[PRAAx] le one B₂) (hQ : Γ ⊢[PRAAx] le one Q)
    (hA₁ : Γ ⊢[PRAAx] le A₁ (num 3 * B₁)) (hA₂ : Γ ⊢[PRAAx] le A₂ (num 3 * B₂))
    (hCQ : Γ ⊢[PRAAx] le C (two * Q))
    (hs3 : Γ ⊢[PRAAx] bounded (coordinate a b tp tn den) (num 3) one)
    (hs1 : Γ ⊢[PRAAx] bounded (coordinate a b tp tn den) A₁ B₁)
    (hs2 : Γ ⊢[PRAAx] bounded (qsub (coordinate a b tp tn den) qone) A₂ B₂)
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tp tn den)
    (hW : Γ ⊢[PRAAx] bounded (weightedPhase K p a b tp tn den (succ k)) C Q) :
    Γ ⊢[PRAAx] distanceBounded (baseRegularized (succ k) K p a b tp tn den A z)
      (baseRegularized k K p a b tp tn den A z)
      (A₁ * A₂ * (num 3 * k + one) * C * unit p + num 6 * B₁ * B₂ * (k * k) * Q * stepSlack k a b tp tn den)
      (num 6 * B₁ * B₂ * (k * k) * Q * unit p) := by
  let N := succ k
  let s := coordinate a b tp tn den
  let x := ratioData k s (num 3)
  let y := data N s
  let Y := ap2 ratioF p x
  let P := firstOrderRatio k s
  let W := weightedPhase K p a b tp tn den
  let F := sampleCost k a b tp tn den (num 3)
  let Uₚ := unit p
  let k3 := pw k (num 3)
  let D₀ := num 6 * B₁ * B₂ * k3 * unit p
  let D := D₀ * Q
  have hUₚ : Γ ⊢[PRAAx] le one Uₚ := unit_positive p
  have hk1 : Γ ⊢[PRAAx] le one N := le_trans hk (le_succ_self k)
  have hk3 := power_positive k (num 3) hk
  have hB12 := positive_product B₁ B₂ hB₁ hB₂
  have hD₀ : Γ ⊢[PRAAx] le one D₀ :=
    positive_product _ Uₚ
      (positive_product _ k3
        (positive_product _ B₂
          (positive_product (num 6) B₁ (Common.one_le_succ (num 5)) hB₁) hB₂) hk3) hUₚ
  have hD : Γ ⊢[PRAAx] le one D := positive_product D₀ Q hD₀ hQ
  have hR := GaussianRadiusExponentialName.name_regular ratioExponentF _ (ratioExponentData k s (num 3))
    (GaussianGammaFiniteApproximantName.exponential_input _ _ (ratio_exponent_regular k s (num 3) hk hs3))
  have hN := name_regular N s hk1
  have hratio := sharp_ratio_error k s A₁ B₁ A₂ B₂ p hk hB₁ hB₂ hA₁ hA₂ hs3 hs1 hs2
  have hD₀' : Γ ⊢[PRAAx] le one (num 6 * B₁ * B₂ * k3 * Uₚ) := hD₀
  have initial := distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _)
    (by dsimp only [D, D₀]; ipra_ring : Γ ⊢[PRAAx] Q * (num 6 * B₁ * B₂ * k3 * Uₚ) ≐ D)
    (distance_mul_left hQ hD₀' hW (distance_symmetric _ _ _ _ hD₀' hratio))
  have hNext := distance_mul_left_one hUₚ (sample_bound ratioF x p hR)
    (raw_against_weight_name N K p a b tp tn den hk1 hb hK)
  have hNorm := distance_symmetric _ _ _ _ hUₚ (multiply_sample_error ratioF nameF x y p hR hN)
  have hRest := cross_diagonal_at p (weight_name_restore k s (num 3) hk hs3)
  have hOld := distance_symmetric _ _ _ _ hUₚ (raw_against_weight_name k K p a b tp tn den hk hb hK)
  have roundoff : Γ ⊢[PRAAx] distanceBounded (qmul Y (W N)) (W k) F Uₚ :=
    distance_triangle_same _ _ _ _ _ _ hUₚ hNext
      (distance_triangle_same _ _ _ _ _ _ hUₚ
        (distance_triangle_same _ _ _ _ _ _ hUₚ hNorm hRest) hOld)
  have hRoundScaled : Γ ⊢[PRAAx] distanceBounded (qmul Y (W N)) (W k)
      (num 6 * B₁ * B₂ * k3 * Q * F) D :=
    distance_radius_mono _ _ F Uₚ (num 6 * B₁ * B₂ * k3 * Q * F) D hUₚ hD
      (by dsimp only [D, D₀, Uₚ]; ipra_le!) roundoff
  have hJoint := distance_triangle_same _ _ _ _ _ _ hD initial hRoundScaled
  have hJoinRad : Γ ⊢[PRAAx] le (C * (A₁ * A₂ * (num 3 * k + one) * Uₚ + num 228 * B₁ * B₂ * k3) +
      num 6 * B₁ * B₂ * k3 * Q * F)
      (A₁ * A₂ * (num 3 * k + one) * C * Uₚ + num 6 * B₁ * B₂ * k3 * Q * (num 76 + F)) := by
    ipra_le 228 * sl (zero_le (B₁ * B₂)) * sl (zero_le k3) * sl hCQ
  have hJointSharp := distance_radius_mono_same hD hJoinRad hJoint
  have hReg := distance_congr (qmul_congr (qadd_congr (.eqRefl qone) (qmul_congr (.eqRefl _) hz.eqSymm)) (.eqRefl _))
    (.eqRefl _) (.eqRefl _) (.eqRefl _) hJointSharp
  have hadj := adjacent_bound k K p a b tp tn den A z _ D hk hD hReg
  have pk3 : Γ ⊢[PRAAx] k3 ≐ k * (k * k) := by
    have p3 := natEq (pw_three_eq (Γ := Γ) k)
    apply deriveNat; ipra_simps; rw [p3]; ring
  have hDcancel : Γ ⊢[PRAAx] D ≐ k * (num 6 * B₁ * B₂ * (k * k) * Q * Uₚ) := by
    have p := natEq pk3
    apply deriveNat; dsimp only [D, D₀, Uₚ]; ipra_simps; rw [p]; ring
  have hD' : Γ ⊢[PRAAx] le one (num 6 * B₁ * B₂ * (k * k) * Q * unit p) :=
    positive_product _ _
      (positive_product _ _
        (positive_product _ _
          (positive_product _ B₂ (positive_product (num 6) B₁ (Common.one_le_succ (num 5)) hB₁) hB₂)
          (positive_product _ _ hk hk)) hQ) hUₚ
  refine distance_radius_mono _ _ _ D _ _ hD hD' ?_ hadj
  have hEq : Γ ⊢[PRAAx]
      k * (A₁ * A₂ * (num 3 * k + one) * C * Uₚ + num 6 * B₁ * B₂ * k3 * Q * (num 76 + F)) *
        (num 6 * B₁ * B₂ * (k * k) * Q * unit p) ≐
      (A₁ * A₂ * (num 3 * k + one) * C * unit p + num 6 * B₁ * B₂ * (k * k) * Q * stepSlack k a b tp tn den) * D := by
    have p := natEq pk3
    apply deriveNat
    dsimp only [D, D₀, Uₚ, stepSlack, F]
    ipra_simps
    rw [p]
    ring
  exact le_congr hEq.eqSymm (.eqRefl _) (le_refl _)

/-! ## Section 3: Square-root dyadic weight estimates for Case 1 (`v k = rootWeight K 1 2 k`) -/

private theorem power_two_pow_swap (X a b : PTm n) :
    Γ ⊢[PRAAx] pw (pw X a) b ≐ pw (pw X b) a :=
  (pw_pow X a b).eqTrans ((congrAp2 powF (mul_comm a b) (.eqRefl X)).eqTrans (pw_pow X b a).eqSymm)

theorem rootWeight_le_half (K a b N : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hlo : Γ ⊢[PRAAx] le b (two * a)) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (rootWeight K a b N) (rootWeight K one two N) := by
  let w := rootWeight K a b N
  let v := rootWeight K one two N
  ipra_cases (lt_or_le v w) as [bad, ok]
  · refine .botE _ (not_succ_le_self zero _ ?_)
    have hw1 : (lt v w :: Γ) ⊢[PRAAx] le one w := le_trans (Common.one_le_succ v) bad
    have hlt2K : (lt v w :: Γ) ⊢[PRAAx] lt (pw two (two * K)) (pw (succ v) two * pw N one) :=
      lt_congr (congrAp2 powF (mul_comm K two) (.eqRefl two)) (.eqRefl _)
        (rw_spec_gt K one two N (lt_of_lt_of_le bad (rw_le K a b N)))
    have hltw : (lt v w :: Γ) ⊢[PRAAx] lt (pw two (two * K)) (pw w two * N) :=
      lt_of_lt_of_le hlt2K (le_congr (.eqRefl _) (congrMul (.eqRefl (pw w two)) (pw_one N))
        (mul_le_mul_right (pw N one) (pw_le_pw two bad)))
    have hb' : (lt v w :: Γ) ⊢[PRAAx] le one b := hb.wk
    have bs := Common.pos_of_one_le hb'
    have hlt_b : (lt v w :: Γ) ⊢[PRAAx] lt (pw (pw two (two * K)) b) (pw (pw w two * N) b) :=
      lt_congr (congrAp2 powF bs.eqSymm (.eqRefl _)) (congrAp2 powF bs.eqSymm (.eqRefl _))
        (PowerCleared.pw_lt_pw (pred b) hltw)
    have hspec : (lt v w :: Γ) ⊢[PRAAx] le (pw (pw w b * pw N a) two) (pw (pw two (K * b)) two) :=
      pw_le_pw two (rw_spec_le K a b N hb.wk)
    have hNpow : (lt v w :: Γ) ⊢[PRAAx] le (pw N b) (pw N (two * a)) :=
      pw_le_pw_exp hN.wk hlo.wk
    have hL : (lt v w :: Γ) ⊢[PRAAx] pw (pw two (two * K)) b ≐ pw (pw two (K * b)) two := by
      have e := natEq (pw_pow (Γ := lt v w :: Γ) two (two * K) b)
      have f := natEq (pw_pow (Γ := lt v w :: Γ) two (K * b) two)
      apply deriveNat
      have mul_eq : (lt v w :: Γ) ⊢[PRAAx] two * K * b ≐ K * b * two := by ipra_ring
      have peq := natEq (congrAp2 powF mul_eq (.eqRefl two))
      rw [e, f, peq]
    have hM1 : (lt v w :: Γ) ⊢[PRAAx] pw (pw w two * N) b ≐ pw (pw w b) two * pw N b := by
      have p1 := natEq (pw_mul_bases (Γ := lt v w :: Γ) (pw w two) N b)
      have p2 := natEq (power_two_pow_swap (Γ := lt v w :: Γ) w two b)
      apply deriveNat; ipra_simps; rw [p1, p2]
    have hM2 : (lt v w :: Γ) ⊢[PRAAx] pw (pw w b * pw N a) two ≐ pw (pw w b) two * pw N (two * a) := by
      have p1 := natEq (pw_mul_bases (Γ := lt v w :: Γ) (pw w b) (pw N a) two)
      have p2 := natEq (pw_pow (Γ := lt v w :: Γ) N a two)
      have p3 := natEq (congrAp2 (Γ := lt v w :: Γ) powF (mul_comm a two) (.eqRefl N))
      apply deriveNat; ipra_simps; rw [p1, p2, p3]
    have hltFinal : (lt v w :: Γ) ⊢[PRAAx] lt (pw (pw two (K * b)) two) (pw (pw w b * pw N a) two) :=
      lt_of_lt_of_le (lt_congr hL hM1 hlt_b)
        (le_congr (.eqRefl _) hM2.eqSymm (mul_le_mul_left (pw (pw w b) two) hNpow))
    have hbot := lt_of_lt_of_le hltFinal hspec
    ipra_le sl hbot
  · exact ok

theorem v_two_bound (K : PTm n) :
    Γ ⊢[PRAAx] le (num 4 * rootWeight K one two two) (num 3 * unit K) := by
  let v2 := rootWeight K one two two
  have hspec := rw_spec_le (Γ := Γ) K one two two Common.one_le_two
  have hsq : Γ ⊢[PRAAx] le ((num 4 * v2) * (num 4 * v2)) ((num 3 * unit K) * (num 3 * unit K)) := by
    have hs' : Γ ⊢[PRAAx] le (two * (v2 * v2)) (unit K * unit K) :=
      le_congr
        ((congrMul (Common.pw_two v2) (pw_one two)).eqTrans (mul_comm _ _))
        ((pw_pow two K two).eqSymm.eqTrans (Common.pw_two (unit K)))
        hspec
    ipra_le 8 * sl hs' + sl (zero_le (unit K)) * sl (zero_le (unit K))
  exact nat_sqrt_mono hsq

theorem v_ge_three (K N k : PTm n)
    (hNK : Γ ⊢[PRAAx] le (num 4 * succ N) (unit K)) (hkN : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] le (num 3) (rootWeight K one two (succ k)) := by
  let u := rootWeight K one two (succ k)
  ipra_cases (lt_or_le u (num 3)) as [bad, ok]
  · refine .botE _ (not_succ_le_self zero _ ?_)
    have hnext := PrincipalRealLeftWeight.next_bound (Γ := Γ) K one two (succ k) (Common.one_le_succ k)
    have hu3 : (lt u (num 3) :: Γ) ⊢[PRAAx] le (succ u) (num 3) := bad
    have hsq : (lt u (num 3) :: Γ) ⊢[PRAAx] le (unit K * unit K) (num 9 * succ k) :=
      le_congr ((pw_pow two K two).eqSymm.eqTrans (Common.pw_two (unit K))).wk
        (by
          have p1 := natEq (Common.pw_two (Γ := lt u (num 3) :: Γ) (num 3))
          have p2 := natEq (pw_one (Γ := lt u (num 3) :: Γ) (succ k))
          apply deriveNat; ipra_simps; rw [p1, p2]; ring)
        (le_trans hnext.wk (Common.mul_le_mul (pw_le_pw two hu3) (le_refl (pw (succ k) one))))
    have hkn1 : (lt u (num 3) :: Γ) ⊢[PRAAx] le (succ k) (succ N) := Order.succ_le_succ hkN.wk
    have hNK' : (lt u (num 3) :: Γ) ⊢[PRAAx] le (num 4 * succ N) (unit K) := hNK.wk
    have hNK2 := AnalyticNumberTheory.PhiLower.le_mul_mono hNK' hNK'
    ipra_le sl hNK2 + sl hsq + 9 * sl hkn1 + 9 * sl (zero_le (succ N)) * sl (zero_le N) +
      7 * sl (zero_le N) * sl (zero_le N) + 14 * sl (zero_le N) + 6
  · exact ok

theorem v_telescope_step (K k : PTm n)
    (hk2 : Γ ⊢[PRAAx] le two k)
    (hu3 : Γ ⊢[PRAAx] le (num 3) (rootWeight K one two (succ k))) :
    let w := rootWeight K one two k
    let u := rootWeight K one two (succ k)
    Γ ⊢[PRAAx] le (num 4 * u) (num 9 * k * monus w u + num 18 * k) := by
  intro w u
  have hk1 : Γ ⊢[PRAAx] le one k := le_trans Common.one_le_two hk2
  have hu1 : Γ ⊢[PRAAx] le one u := le_trans (Common.one_le_succ two) hu3
  have huw : Γ ⊢[PRAAx] le u w := rw_anti K one two (le_succ_self k)
  let d := monus w u
  have ed := eq_add_of_le huw
  have hadj := PrincipalRealLeftWeight.adjacent (Γ := Γ) K one two k (le_refl one) Common.one_le_two
  have hadj5 : Γ ⊢[PRAAx] le (num 4 * k * w) (num 5 * k * succ u) := by
    ipra_le 2 * sl hadj + sl hk2 * sl (zero_le (succ u))
  have hw5 : Γ ⊢[PRAAx] le (num 4 * w) (num 5 * succ u) :=
    Common.mul_cancel_le hk1 (le_congr (by ipra_ring) (by ipra_ring) hadj5)
  have hd_le_u : Γ ⊢[PRAAx] le (d + one) u := by
    have h4 : Γ ⊢[PRAAx] le (num 4 * (d + one)) (num 4 * u) := by
      have e := natEq ed
      ipra_le sl hw5 + 3 * sl hu3 with (-4) * e
    exact Common.mul_cancel_le (Common.one_le_succ (num 3)) h4
  have hnext := PrincipalRealLeftWeight.next_bound (Γ := Γ) K one two k hk1
  have hspec := rw_spec_le (Γ := Γ) K one two (succ k) Common.one_le_two
  have hchain := le_trans hspec hnext
  have hsq : Γ ⊢[PRAAx] le (u * u * succ k) (succ w * succ w * k) :=
    le_congr
      (congrMul (Common.pw_two u) (pw_one (succ k)))
      (congrMul (Common.pw_two (succ w)) (pw_one k))
      hchain
  have h4step : Γ ⊢[PRAAx] le (num 4 * u * u) (num 9 * k * (d + one) * succ u) := by
    have hwu9 : Γ ⊢[PRAAx] le (num 4 * (w + u + one)) (num 9 * succ u) := by
      ipra_le sl hw5
    have hdiff : Γ ⊢[PRAAx] succ w * succ w * k ≐ u * u * k + k * (w + u + one) * (d + one) := by
      have e := natEq ed; apply deriveNat; ipra_simps; rw [e]; ring
    have huu : Γ ⊢[PRAAx] le (u * u) (k * (w + u + one) * (d + one)) := by
      have e := natEq hdiff
      ipra_le sl hsq with e
    have hprod := Common.mul_le_mul (mul_le_mul_left k hwu9) (le_refl (d + one))
    ipra_le 4 * sl huu + sl hprod
  have hfin : Γ ⊢[PRAAx] le (num 4 * u * u) ((num 9 * k * d + num 18 * k) * u) := by
    have hmult := mul_le_mul_left (num 9 * k) hd_le_u
    ipra_le sl h4step + sl hmult
  exact Common.mul_cancel_le hu1 (show Γ ⊢[PRAAx] le (u * (num 4 * u)) (u * (num 9 * k * d + num 18 * k)) from by
    ipra_le sl hfin)

/-! ## Section 4: Case 2 (`b ≤ a ≤ 2*b`) telescoping -/

private theorem case2_step (m K p a b tp tn den A z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hba : Γ ⊢[PRAAx] le b a) (hhi : Γ ⊢[PRAAx] le a (two * b))
    (hgam : Γ ⊢[PRAAx] le (num 16 * ad tp tn) den)
    (hp7 : Γ ⊢[PRAAx] le (num 7) p) (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tp tn den) :
    Γ ⊢[PRAAx] distanceBounded (baseRegularized (succ m) K p a b tp tn den A z)
      (baseRegularized m K p a b tp tn den A z)
      (num 3 * a * unit p + num 4 * b * m * succ m * stepSlack m a b tp tn den)
      (num 4 * b * m * succ m * unit p) := by
  have hm1 : Γ ⊢[PRAAx] le one (succ m) := Common.one_le_succ m
  have hb12 := coord_bounds_case2 a b tp tn den hb hd hba hhi hgam
  have hs3 := coord_bound_three a b tp tn den hb hd hhi hgam
  have hpow := power_weight one K a b (succ m) hb (by ipra_le! with [hba]) hm1
  have hpow' : Γ ⊢[PRAAx] le (succ m * rootWeight K a b (succ m)) (unit K) :=
    le_congr (congrMul (pw_one (succ m)) (.eqRefl _)) (.eqRefl _) hpow
  have hW' := weighted_phase_of_weight (succ m) K p (succ m) a b tp tn den hp7 hm1 hm1 hpow' hd
  have hW : Γ ⊢[PRAAx] bounded (weightedPhase K p a b tp tn den (succ m)) (num 65) (num 64 * succ m) :=
    bound_congr (.eqRefl _) (.eqRefl _) (mul_comm _ _) hW'
  have h32b : Γ ⊢[PRAAx] le one (num 32 * b) := positive_product (num 32) b (Common.one_le_succ (num 31)) hb
  have h32 : Γ ⊢[PRAAx] le one (num 32 : PTm n) := Common.one_le_succ (num 31)
  have hQ : Γ ⊢[PRAAx] le one (num 64 * succ m) := positive_product (num 64) (succ m) (Common.one_le_succ (num 63)) hm1
  have hCQ : Γ ⊢[PRAAx] le (num 65 : PTm n) (two * (num 64 * succ m)) := by ipra_le 128 * sl (zero_le m) + 63
  have hadj := adjacent_step_of_ratio m K p a b tp tn den (num 33 * a) (num 32 * b) (num 33) (num 32)
    (num 65) (num 64 * succ m) A z hm hb hK h32b h32 hQ
    (by ipra_le! with [hhi]) (by ipra_le!) hCQ hs3 hb12.andE₁ hb12.andE₂ hz hW
  have hD1 : Γ ⊢[PRAAx] le one (num 6 * (num 32 * b) * num 32 * (m * m) * (num 64 * succ m) * unit p) :=
    positive_product _ _
      (positive_product _ _
        (positive_product _ _
          (positive_product _ (num 32) (positive_product (num 6) _ (Common.one_le_succ (num 5)) h32b) h32)
          (positive_product _ _ hm hm)) hQ) (unit_positive p)
  have hD2 : Γ ⊢[PRAAx] le one (num 4 * b * m * succ m * unit p) :=
    positive_product _ _
      (positive_product _ _ (positive_product _ _ (positive_product (num 4) b (Common.one_le_succ (num 3)) hb) hm) hm1)
      (unit_positive p)
  have hD2' : Γ ⊢[PRAAx] le one (num 4 * b * m * succ m * unit p) := hD2
  refine distance_radius_mono _ _ _ _ _ _ hD1 hD2' ?_ hadj
  have hrad : Γ ⊢[PRAAx] le (num 70785 * a * (num 3 * m + one) * b * unit p)
      (num 294912 * a * m * b * unit p) := by
    have hcoeff : Γ ⊢[PRAAx] le (num 70785 * (num 3 * m + one)) (num 294912 * m) := by
      ipra_le 70785 * sl hm + 11772 * sl (zero_le m)
    exact le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_right (b * unit p) (mul_le_mul_left a hcoeff))
  ipra_le 4 * sl (zero_le m) * sl (zero_le (succ m)) * sl (zero_le (unit p)) * sl hrad

private theorem slackSum_congr (a b tp tn den : PTm n) {U V : PTm n}
    (h : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] slackSum U a b tp tn den ≐ slackSum V a b tp tn den :=
  congrAp2 slackSumF h (.eqRefl _)

private theorem rootWeight_congr (K a b : PTm n) {U V : PTm n}
    (h : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] rootWeight K a b U ≐ rootWeight K a b V := by
  ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl K, .eqRefl a, .eqRefl b, h]

private theorem case2_lower_error (N K p a b tp tn den A z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hba : Γ ⊢[PRAAx] le b a) (hhi : Γ ⊢[PRAAx] le a (two * b))
    (hgam : Γ ⊢[PRAAx] le (num 16 * ad tp tn) den)
    (hp7 : Γ ⊢[PRAAx] le (num 7) p)
    (hps : Γ ⊢[PRAAx] le (num 64 * b * slackSum N a b tp tn den) (unit p))
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tp tn den) :
    Γ ⊢[PRAAx] distanceBounded (baseRegularized N K p a b tp tn den A z) (coordinate a b tp tn den)
      (num 15 * a) (num 16 * b) := by
  let sh (u : PTm n) := Syn.shift u
  have hb0 : Γ.map Fm.shift ⊢[PRAAx] le one (sh b) := by
    simpa [sh, Fm.shift, Syn.shift] using hb.shift
  have hd0 : Γ.map Fm.shift ⊢[PRAAx] le one (sh den) := by
    simpa [sh, Fm.shift, Syn.shift] using hd.shift
  have hba0 : Γ.map Fm.shift ⊢[PRAAx] le (sh b) (sh a) := by
    simpa [sh, Fm.shift, Syn.shift] using hba.shift
  have hhi0 : Γ.map Fm.shift ⊢[PRAAx] le (sh a) (two * sh b) := by
    simpa [sh, Fm.shift, Syn.shift, PTm.subst_mul, two, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hhi.shift
  have hgam0 : Γ.map Fm.shift ⊢[PRAAx] le (num 16 * ad (sh tp) (sh tn)) (sh den) := by
    simpa [sh, Fm.shift, Syn.shift, PTm.subst_mul, PTm.subst_num] using hgam.shift
  have hp70 : Γ.map Fm.shift ⊢[PRAAx] le (num 7) (sh p) := by
    simpa [sh, Fm.shift, Syn.shift, PTm.subst_num] using hp7.shift
  have hK0 : Γ.map Fm.shift ⊢[PRAAx] le (rawClock (sh p) (sh b)) (sh K) := by
    simpa [sh, Fm.shift, Syn.shift, subst_rawClock] using hK.shift
  have hz0 : Γ.map Fm.shift ⊢[PRAAx] qadd (regularizingFactor (sh A) (sh z)) qone ≐
      coordinate (sh a) (sh b) (sh tp) (sh tn) (sh den) := by
    simpa [sh, Fm.shift, Syn.shift, subst_qadd, subst_regularizingFactor, subst_qone,
      subst_coordinate] using hz.shift
  have all : Γ ⊢[PRAAx] .all
      (distanceBounded
        (baseRegularized (succ (var 0)) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) (sh A) (sh z))
        (coordinate (sh a) (sh b) (sh tp) (sh tn) (sh den))
        (num 3 * sh a * var 0 * unit (sh p) +
          num 4 * sh b * succ (var 0) * slackSum (succ (var 0)) (sh a) (sh b) (sh tp) (sh tn) (sh den))
        (num 4 * sh b * succ (var 0) * unit (sh p))) := by
    ipra_qfind (le_QF _ _) [sh, GaussianRationalMetric.subst_distanceBounded, subst_baseRegularized,
      subst_coordinate, subst_slackSum, subst_unit,
      PTm.subst_add, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, PTm.subst_num]
    · have h4bu := positive_product (num 4 * b * one) (unit p)
        (positive_product (num 4 * b) one (positive_product (num 4) b (Common.one_le_succ (num 3)) hb) (le_refl one))
        (unit_positive p)
      have hzero : Γ ⊢[PRAAx] num 3 * a * zero * unit p + num 4 * b * one * slackSum one a b tp tn den ≐ zero := by
        have es := natEq (slackSum_one (Γ := Γ) a b tp tn den)
        apply deriveNat; ipra_simps; rw [es]; ring
      exact distance_congr (baseRegularized_one K p a b tp tn den A z hz).eqSymm (.eqRefl _) hzero.eqSymm (.eqRefl _)
        (bound_congr (GaussianCoefficientNormOrder.qsub_self _).eqSymm (.eqRefl _) (.eqRefl _)
          (GaussianMonicResidualRadius.zero_bounded zero (num 4 * b * one * unit p) h4bu))
    · let m : PTm (n + 1) := var 0
      let k : PTm (n + 1) := succ m
      let S_k := slackSum k (sh a) (sh b) (sh tp) (sh tn) (sh den)
      let D_k := num 4 * sh b * k * unit (sh p)
      let Δ := distanceBounded (baseRegularized k (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) (sh A) (sh z))
        (coordinate (sh a) (sh b) (sh tp) (sh tn) (sh den))
        (num 3 * sh a * m * unit (sh p) + num 4 * sh b * k * S_k) D_k :: Γ.map Fm.shift
      have hk : Δ ⊢[PRAAx] le one k := Common.one_le_succ m
      have hk1 : Δ ⊢[PRAAx] le one (succ k) := Common.one_le_succ k
      have hbSh : Δ ⊢[PRAAx] le one (sh b) := hb0.wk
      have hstep := case2_step k (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) (sh A) (sh z)
        hk hbSh hd0.wk hba0.wk hhi0.wk hgam0.wk hp70.wk hK0.wk hz0.wk
      let D_step := num 4 * sh b * k * succ k * unit (sh p)
      have hD_k : Δ ⊢[PRAAx] le one D_k :=
        positive_product _ _ (positive_product _ _ (positive_product (num 4) (sh b) (Common.one_le_succ (num 3)) hbSh) hk)
          (unit_positive (sh p))
      have hD_step : Δ ⊢[PRAAx] le one D_step :=
        positive_product _ _ (positive_product _ _ (positive_product _ _
          (positive_product (num 4) (sh b) (Common.one_le_succ (num 3)) hbSh) hk) hk1) (unit_positive (sh p))
      have hD_next : Δ ⊢[PRAAx] le one (num 4 * sh b * succ k * unit (sh p)) :=
        positive_product _ _ (positive_product _ _ (positive_product (num 4) (sh b) (Common.one_le_succ (num 3)) hbSh) hk1)
          (unit_positive (sh p))
      have ihScaled : Δ ⊢[PRAAx] distanceBounded (baseRegularized k (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) (sh A) (sh z))
          (coordinate (sh a) (sh b) (sh tp) (sh tn) (sh den))
          (succ k * (num 3 * sh a * m * unit (sh p) + num 4 * sh b * k * S_k)) D_step :=
        distance_radius_mono _ _ _ D_k _ D_step hD_k hD_step
          (le_congr (by apply deriveNat; dsimp only [D_k, D_step]; ipra_simps; ring) (.eqRefl _) (le_refl _)) Prf.hyp0
      have hjoint := distance_triangle_same _ _ _ _ _ D_step hD_step hstep ihScaled
      refine distance_radius_mono _ _ _ D_step _ _ hD_step hD_next ?_ hjoint
      have hEq : Δ ⊢[PRAAx]
          ((num 3 * sh a * unit (sh p) + num 4 * sh b * k * succ k * stepSlack k (sh a) (sh b) (sh tp) (sh tn) (sh den)) +
              succ k * (num 3 * sh a * m * unit (sh p) + num 4 * sh b * k * S_k)) *
            (num 4 * sh b * succ k * unit (sh p)) ≐
          (num 3 * sh a * k * unit (sh p) + num 4 * sh b * succ k * slackSum (succ k) (sh a) (sh b) (sh tp) (sh tn) (sh den)) *
            D_step := by
        have es := natEq (slackSum_succ (Γ := Δ) k (sh a) (sh b) (sh tp) (sh tn) (sh den))
        apply deriveNat
        dsimp only [D_step, S_k, k, m]
        ipra_simps
        rw [es]
        ring
      exact le_congr hEq.eqSymm (.eqRefl _) (le_refl _)
  have hinst : Γ ⊢[PRAAx] distanceBounded
      (baseRegularized (succ (pred N)) K p a b tp tn den A z) (coordinate a b tp tn den)
      (num 3 * a * pred N * unit p + num 4 * b * succ (pred N) * slackSum (succ (pred N)) a b tp tn den)
      (num 4 * b * succ (pred N) * unit p) := by
    simpa [sh, GaussianRationalMetric.subst_distanceBounded, subst_baseRegularized,
      subst_coordinate, subst_slackSum, subst_unit,
      PTm.subst_add, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, PTm.subst_num] using all.allE (pred N)
  have posN := Common.pos_of_one_le hN
  have hbase : Γ ⊢[PRAAx] distanceBounded (baseRegularized N K p a b tp tn den A z) (coordinate a b tp tn den)
      (num 3 * a * pred N * unit p + num 4 * b * N * slackSum N a b tp tn den) (num 4 * b * N * unit p) := by
    have hr := (congrAdd (.eqRefl (num 3 * a * pred N * unit p)) (congrMul (congrMul (.eqRefl (num 4 * b)) posN.eqSymm) (slackSum_congr a b tp tn den posN.eqSymm)))
    have hdN : Γ ⊢[PRAAx] num 4 * b * succ (pred N) * unit p ≐ num 4 * b * N * unit p :=
      congrMul (congrMul (.eqRefl (num 4 * b)) posN.eqSymm) (.eqRefl _)
    exact distance_congr (baseRegularized_congr K p a b tp tn den A z posN.eqSymm) (.eqRefl _) hr hdN hinst
  have hD : Γ ⊢[PRAAx] le one (num 4 * b * N * unit p) :=
    positive_product _ _ (positive_product _ _ (positive_product (num 4) b (Common.one_le_succ (num 3)) hb) hN) (unit_positive p)
  have h16b : Γ ⊢[PRAAx] le one (num 16 * b) := positive_product (num 16) b (Common.one_le_succ (num 15)) hb
  refine distance_radius_mono _ _ _ _ _ _ hD h16b ?_ hbase
  have ha : Γ ⊢[PRAAx] le one a := le_trans hb hba
  have hpred : Γ ⊢[PRAAx] le (pred N) N := le_congr (.eqRefl _) posN.eqSymm (le_succ_self (pred N))
  ipra_le 48 * sl (zero_le a) * sl (zero_le b) * sl (zero_le (unit p)) * sl hpred +
    sl (zero_le b) * sl (zero_le N) * (sl (zero_le a) * sl hps + 64 * sl (zero_le b) * sl (zero_le (slackSum N a b tp tn den)) * sl ha +
      11 * sl (zero_le a) * sl (zero_le (unit p)))

/-! ## Section 5: Case 1 (`a ≤ b ≤ 2*a`) dyadic square-root telescoping -/

private theorem case1_weight_phase (k K p a b tp tn den : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hlo : Γ ⊢[PRAAx] le b (two * a)) (hp7 : Γ ⊢[PRAAx] le (num 7) p) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b tp tn den (succ k))
      (num 65 * rootWeight K one two (succ k)) (num 64 * unit K) := by
  have hk1 := le_trans hk (le_succ_self k)
  have hw := bounded_radius_mono _ _ _ _ _ (unit_positive K) (unit_positive K)
    (mul_le_mul_right (unit K) (rootWeight_le_half K a b (succ k) hb hlo hk1))
    (weight_bound K a b (succ k))
  exact bound_congr (.eqRefl _) (mul_comm _ _) (mul_comm _ _)
    (bounded_product _ _ _ _ _ _ (unit_positive K) (Common.one_le_succ (num 63))
      hw (phase_bound p (succ k) tp tn den hk1 hd hp7))

private theorem case1_step_one (K p a b tp tn den A z : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hab : Γ ⊢[PRAAx] le a b) (hlo : Γ ⊢[PRAAx] le b (two * a))
    (hgam : Γ ⊢[PRAAx] le (num 16 * ad tp tn) den)
    (hp7 : Γ ⊢[PRAAx] le (num 7) p) (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tp tn den) :
    Γ ⊢[PRAAx] distanceBounded (baseRegularized two K p a b tp tn den A z) (coordinate a b tp tn den)
      (a * (num 150280 * unit K) * unit p + num 524288 * b * unit K * slackSum two a b tp tn den)
      (num 524288 * b * unit K * unit p) := by
  let v2 := rootWeight K one two two
  have hb12 := coord_bounds_case1 a b tp tn den hb hd hab hlo hgam
  have hhi : Γ ⊢[PRAAx] le a (two * b) := by ipra_le sl hab + sl (zero_le b)
  have hs3 := coord_bound_three a b tp tn den hb hd hhi hgam
  have hW := case1_weight_phase one K p a b tp tn den (le_refl one) hb hd hlo hp7
  have hv2 := v_two_bound (Γ := Γ) K
  have hCQ : Γ ⊢[PRAAx] le (num 65 * v2) (two * (num 64 * unit K)) := by
    ipra_le 32 * sl hv2 + 32 * sl (zero_le (unit K)) + 63 * sl (zero_le v2)
  have h16b : Γ ⊢[PRAAx] le one (num 16 * b) := positive_product (num 16) b (Common.one_le_succ (num 15)) hb
  have h32 : Γ ⊢[PRAAx] le one (num 32 : PTm n) := Common.one_le_succ (num 31)
  have h64K : Γ ⊢[PRAAx] le one (num 64 * unit K) :=
    positive_product (num 64) (unit K) (Common.one_le_succ (num 63)) (unit_positive K)
  have hadj := adjacent_step_of_ratio one K p a b tp tn den (num 17 * a) (num 16 * b) (num 17) (num 32)
    (num 65 * v2) (num 64 * unit K) A z (le_refl one) hb hK h16b h32 h64K
    (by ipra_le! with [hhi]) (by ipra_le!) hCQ hs3 hb12.andE₁ hb12.andE₂ hz hW
  have es := natEq (slackSum_two (Γ := Γ) a b tp tn den)
  have hadj' : Γ ⊢[PRAAx] distanceBounded (baseRegularized two K p a b tp tn den A z) (coordinate a b tp tn den)
      (num 75140 * a * v2 * unit p + num 196608 * b * unit K * slackSum two a b tp tn den)
      (num 6 * (num 16 * b) * num 32 * (one * one) * (num 64 * unit K) * unit p) := by
    refine distance_congr (.eqRefl _) (baseRegularized_one K p a b tp tn den A z hz) ?_ (.eqRefl _) hadj
    apply deriveNat; dsimp only [v2]; ipra_simps; rw [es]; ring
  have hD1 : Γ ⊢[PRAAx] le one (num 6 * (num 16 * b) * num 32 * (one * one) * (num 64 * unit K) * unit p) :=
    positive_product _ _
      (positive_product _ _
        (positive_product _ _
          (positive_product _ _ (positive_product (num 6) _ (Common.one_le_succ (num 5)) h16b) h32)
          (positive_product one one (le_refl one) (le_refl one))) h64K) (unit_positive p)
  have hD2 : Γ ⊢[PRAAx] le one (num 524288 * b * unit K * unit p) :=
    positive_product _ _
      (positive_product _ _ (positive_product (num 524288) b (Common.one_le_succ (num 524287)) hb) (unit_positive K))
      (unit_positive p)
  refine distance_radius_mono _ _ _ _ _ _ hD1 hD2 ?_ hadj'
  ipra_le 9848750080 * sl (zero_le a) * sl (zero_le b) * sl (zero_le (unit K)) *
    sl (zero_le (unit p)) * sl (zero_le (unit p)) * sl hv2

private theorem case1_step_ge_two (k K p a b tp tn den A z : PTm n)
    (hk2 : Γ ⊢[PRAAx] le two k) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hab : Γ ⊢[PRAAx] le a b) (hlo : Γ ⊢[PRAAx] le b (two * a))
    (hgam : Γ ⊢[PRAAx] le (num 16 * ad tp tn) den)
    (hp7 : Γ ⊢[PRAAx] le (num 7) p) (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tp tn den)
    (hu3 : Γ ⊢[PRAAx] le (num 3) (rootWeight K one two (succ k))) :
    let v (m : PTm n) := rootWeight K one two m
    Γ ⊢[PRAAx] distanceBounded (baseRegularized (succ k) K p a b tp tn den A z)
      (baseRegularized k K p a b tp tn den A z)
      (a * (num 394485 * monus (v k) (v (succ k)) + num 788970) * unit p +
        num 524288 * b * unit K * stepSlack k a b tp tn den)
      (num 524288 * b * unit K * unit p) := by
  intro v
  have hk := le_trans Common.one_le_two hk2
  have hb12 := coord_bounds_case1 a b tp tn den hb hd hab hlo hgam
  have hhi : Γ ⊢[PRAAx] le a (two * b) := by ipra_le sl hab + sl (zero_le b)
  have hs3 := coord_bound_three a b tp tn den hb hd hhi hgam
  have hW := case1_weight_phase k K p a b tp tn den hk hb hd hlo hp7
  have hCQ : Γ ⊢[PRAAx] le (num 65 * v (succ k)) (two * (num 64 * unit K)) := by
    have hrwk : Γ ⊢[PRAAx] le (v (succ k)) (unit K) := rw_le K one two (succ k)
    ipra_le 65 * sl hrwk + 63 * sl (zero_le (unit K))
  have h16b : Γ ⊢[PRAAx] le one (num 16 * b) := positive_product (num 16) b (Common.one_le_succ (num 15)) hb
  have h32 : Γ ⊢[PRAAx] le one (num 32 : PTm n) := Common.one_le_succ (num 31)
  have h64K : Γ ⊢[PRAAx] le one (num 64 * unit K) :=
    positive_product (num 64) (unit K) (Common.one_le_succ (num 63)) (unit_positive K)
  have hadj := adjacent_step_of_ratio k K p a b tp tn den (num 17 * a) (num 16 * b) (num 17) (num 32)
    (num 65 * v (succ k)) (num 64 * unit K) A z hk hb hK h16b h32 h64K
    (by ipra_le! with [hhi]) (by ipra_le!) hCQ hs3 hb12.andE₁ hb12.andE₂ hz hW
  have hD1 : Γ ⊢[PRAAx] le one (num 6 * (num 16 * b) * num 32 * (k * k) * (num 64 * unit K) * unit p) :=
    positive_product _ _
      (positive_product _ _
        (positive_product _ _
          (positive_product _ _ (positive_product (num 6) _ (Common.one_le_succ (num 5)) h16b) h32)
          (positive_product _ _ hk hk)) h64K) (unit_positive p)
  have hD2 : Γ ⊢[PRAAx] le one (num 524288 * b * unit K * unit p) :=
    positive_product _ _
      (positive_product _ _ (positive_product (num 524288) b (Common.one_le_succ (num 524287)) hb) (unit_positive K))
      (unit_positive p)
  refine distance_radius_mono _ _ _ _ _ _ hD1 hD2 ?_ hadj
  have vt := v_telescope_step K k hk2 hu3
  have h3k : Γ ⊢[PRAAx] le (two * (num 3 * k + one)) (num 7 * k) := by ipra_le sl hk2
  ipra_le 1231093760 * sl (zero_le a) * sl (zero_le b) * sl (zero_le (unit K)) *
    sl (zero_le (unit p)) * sl (zero_le (unit p)) *
    (7 * sl (zero_le k) * sl vt + 4 * sl h3k * sl (zero_le (v (succ k))))

private theorem case1_base_rad_eq (K a b p s2 : PTm n) :
    Γ ⊢[PRAAx] a * (num 150280 * unit K +
        num 394485 * monus (rootWeight K one two two) (rootWeight K one two two) +
        num 788970 * zero) * unit p +
        num 524288 * b * unit K * s2 ≐
      a * (num 150280 * unit K) * unit p + num 524288 * b * unit K * s2 := by
  have em := natEq (monus_self (Γ := Γ) (rootWeight K one two two))
  apply deriveNat; ipra_simps; rw [em]; ring

private theorem case1_step_rad_eq (a b uK uP v2 vk vsk Sk Ssk stepS m : PTm n)
    (h1 : Γ ⊢[PRAAx] v2 ≐ vk + monus v2 vk)
    (h2 : Γ ⊢[PRAAx] vk ≐ vsk + monus vk vsk)
    (h3 : Γ ⊢[PRAAx] v2 ≐ vsk + monus v2 vsk)
    (hs : Γ ⊢[PRAAx] Ssk ≐ Sk + stepS) :
    Γ ⊢[PRAAx] (a * (num 394485 * monus vk vsk + num 788970) * uP + num 524288 * b * uK * stepS) +
        (a * (num 150280 * uK + num 394485 * monus v2 vk + num 788970 * m) * uP + num 524288 * b * uK * Sk) ≐
      a * (num 150280 * uK + num 394485 * monus v2 vsk + num 788970 * succ m) * uP + num 524288 * b * uK * Ssk := by
  have e1 := natEq h1
  have e2 := natEq h2
  have e3 := natEq h3
  have es := natEq hs
  apply deriveNat; ipra_simps
  linear_combination (394485 * Groth.ι (IPRA.Q.mk Γ a) * Groth.ι (IPRA.Q.mk Γ uP)) * (-e1 - e2 + e3) -
    (524288 * Groth.ι (IPRA.Q.mk Γ b) * Groth.ι (IPRA.Q.mk Γ uK)) * es

private theorem case1_lower_error (N K p a b tp tn den A z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hab : Γ ⊢[PRAAx] le a b) (hlo : Γ ⊢[PRAAx] le b (two * a))
    (hgam : Γ ⊢[PRAAx] le (num 16 * ad tp tn) den)
    (hp7 : Γ ⊢[PRAAx] le (num 7) p)
    (hps : Γ ⊢[PRAAx] le (num 64 * b * slackSum N a b tp tn den) (unit p))
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (hKU : Γ ⊢[PRAAx] le (num 128 * N) (unit K))
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tp tn den) :
    Γ ⊢[PRAAx] distanceBounded (baseRegularized N K p a b tp tn den A z) (coordinate a b tp tn den)
      (num 15 * a) (num 16 * b) := by
  have ha1 : Γ ⊢[PRAAx] le one a := by
    ipra_cases (zero_or_succ a) as [ha0, has] with [hb, hlo]
    · refine .botE _ (not_succ_le_self zero _ ?_)
      have e := natEq ha0
      ipra_le sl hb + sl hlo with 2 * e
    · exact Order.zero_lt_of_eq_succ has
  ipra_cases (lt_or_le N two) as [hNlt, hN2]
  · have hN1 : (lt N two :: Γ) ⊢[PRAAx] N ≐ one := le_antisymm (Order.le_of_lt_succ hNlt) hN.wk
    have h16b : (lt N two :: Γ) ⊢[PRAAx] le one (num 16 * b) :=
      positive_product (num 16) b (Common.one_le_succ (num 15)) hb.wk
    have hbaseEq := (baseRegularized_congr K p a b tp tn den A z hN1).eqTrans
      (baseRegularized_one K p a b tp tn den A z hz.wk)
    exact distance_congr hbaseEq.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (bound_congr (GaussianCoefficientNormOrder.qsub_self _).eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianMonicResidualRadius.zero_bounded zero (num 16 * b) h16b) |> fun h =>
        bounded_radius_mono _ zero (num 16 * b) (num 15 * a) (num 16 * b) h16b h16b
          (le_congr (zero_mul (num 16 * b)).eqSymm (.eqRefl _) (zero_le _)) h)
  · let Δ := le two N :: Γ
    have hN' : Δ ⊢[PRAAx] le one N := hN.wk
    have hbΔ : Δ ⊢[PRAAx] le one b := hb.wk
    have hdΔ : Δ ⊢[PRAAx] le one den := hd.wk
    have habΔ : Δ ⊢[PRAAx] le a b := hab.wk
    have hloΔ : Δ ⊢[PRAAx] le b (two * a) := hlo.wk
    have hgamΔ : Δ ⊢[PRAAx] le (num 16 * ad tp tn) den := hgam.wk
    have hp7Δ : Δ ⊢[PRAAx] le (num 7) p := hp7.wk
    have hKΔ : Δ ⊢[PRAAx] le (rawClock p b) K := hK.wk
    have hzΔ : Δ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tp tn den := hz.wk
    have hNK : Δ ⊢[PRAAx] le (num 4 * succ N) (unit K) := by
      ipra_le sl hKU.wk + 124 * sl hN' + 120
    let sh (u : PTm n) := Syn.shift u
    have hb0 : Δ.map Fm.shift ⊢[PRAAx] le one (sh b) := by
      simpa [sh, Fm.shift, Syn.shift] using hbΔ.shift
    have hd0 : Δ.map Fm.shift ⊢[PRAAx] le one (sh den) := by
      simpa [sh, Fm.shift, Syn.shift] using hdΔ.shift
    have hab0 : Δ.map Fm.shift ⊢[PRAAx] le (sh a) (sh b) := by
      simpa [sh, Fm.shift, Syn.shift] using habΔ.shift
    have hlo0 : Δ.map Fm.shift ⊢[PRAAx] le (sh b) (two * sh a) := by
      simpa [sh, Fm.shift, Syn.shift, PTm.subst_mul, two, one, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero] using hloΔ.shift
    have hgam0 : Δ.map Fm.shift ⊢[PRAAx] le (num 16 * ad (sh tp) (sh tn)) (sh den) := by
      simpa [sh, Fm.shift, Syn.shift, PTm.subst_mul, PTm.subst_num] using hgamΔ.shift
    have hp70 : Δ.map Fm.shift ⊢[PRAAx] le (num 7) (sh p) := by
      simpa [sh, Fm.shift, Syn.shift, PTm.subst_num] using hp7Δ.shift
    have hK0 : Δ.map Fm.shift ⊢[PRAAx] le (rawClock (sh p) (sh b)) (sh K) := by
      simpa [sh, Fm.shift, Syn.shift, subst_rawClock] using hKΔ.shift
    have hz0 : Δ.map Fm.shift ⊢[PRAAx] qadd (regularizingFactor (sh A) (sh z)) qone ≐
        coordinate (sh a) (sh b) (sh tp) (sh tn) (sh den) := by
      simpa [sh, Fm.shift, Syn.shift, subst_qadd, subst_regularizingFactor, subst_qone,
        subst_coordinate] using hzΔ.shift
    have hNK0 : Δ.map Fm.shift ⊢[PRAAx] le (num 4 * succ (sh N)) (unit (sh K)) := by
      simpa [Δ, sh, Fm.shift, Syn.shift, subst_le, subst_unit, PTm.subst_mul, PTm.subst_num,
        ConciseIPRA.PTm.subst_succ] using hNK.shift
    have all : Δ ⊢[PRAAx] .all (le (succ (succ (var 0))) (sh N) ⟶
        distanceBounded
          (baseRegularized (succ (succ (var 0))) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) (sh A) (sh z))
          (coordinate (sh a) (sh b) (sh tp) (sh tn) (sh den))
          (sh a * (num 150280 * unit (sh K) +
              num 394485 * monus (rootWeight (sh K) one two two) (rootWeight (sh K) one two (succ (succ (var 0)))) +
              num 788970 * var 0) * unit (sh p) +
            num 524288 * sh b * unit (sh K) * slackSum (succ (succ (var 0))) (sh a) (sh b) (sh tp) (sh tn) (sh den))
          (num 524288 * sh b * unit (sh K) * unit (sh p))) := by
      ipra_qfind (⟨le_QF _ _, le_QF _ _⟩) [sh, Fm.subst_imp, subst_le, GaussianRationalMetric.subst_distanceBounded,
        subst_baseRegularized, subst_coordinate, subst_slackSum, subst_unit, subst_rootWeight,
        PTm.subst_add, PTm.subst_mul, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero, PTm.subst_num, one, two]
      · refine .impI ?_
        let Δ0 := le (succ (succ zero)) N :: Δ
        have hstep1 := case1_step_one K p a b tp tn den A z (hbΔ.wk : Δ0 ⊢[PRAAx] _) (hdΔ.wk : Δ0 ⊢[PRAAx] _)
          (habΔ.wk : Δ0 ⊢[PRAAx] _) (hloΔ.wk : Δ0 ⊢[PRAAx] _) (hgamΔ.wk : Δ0 ⊢[PRAAx] _)
          (hp7Δ.wk : Δ0 ⊢[PRAAx] _) (hKΔ.wk : Δ0 ⊢[PRAAx] _) (hzΔ.wk : Δ0 ⊢[PRAAx] _)
        exact distance_congr (.eqRefl _) (.eqRefl _)
          (case1_base_rad_eq (Γ := Δ0) K a b p (slackSum two a b tp tn den)).eqSymm (.eqRefl _) hstep1
      · let m : PTm (n + 1) := var 0
        let k : PTm (n + 1) := succ (succ m)
        let D₁ := num 524288 * sh b * unit (sh K) * unit (sh p)
        let v (t : PTm (n + 1)) := rootWeight (sh K) one two t
        let ihF : Fm PTm (n + 1) := le k (sh N) ⟶
          distanceBounded (baseRegularized k (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) (sh A) (sh z))
            (coordinate (sh a) (sh b) (sh tp) (sh tn) (sh den))
            (sh a * (num 150280 * unit (sh K) + num 394485 * monus (v two) (v k) + num 788970 * m) * unit (sh p) +
              num 524288 * sh b * unit (sh K) * slackSum k (sh a) (sh b) (sh tp) (sh tn) (sh den))
            D₁
        refine .impI ?_
        let Δ' := le (succ k) (sh N) :: ihF :: Δ.map Fm.shift
        have h2k : Δ' ⊢[PRAAx] le two k := Order.succ_le_succ (Common.one_le_succ m)
        have hkN : Δ' ⊢[PRAAx] le k (sh N) := le_trans (le_succ_self k) Prf.hyp0
        have ih : Δ' ⊢[PRAAx]
            distanceBounded (baseRegularized k (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) (sh A) (sh z))
              (coordinate (sh a) (sh b) (sh tp) (sh tn) (sh den))
              (sh a * (num 150280 * unit (sh K) + num 394485 * monus (v two) (v k) + num 788970 * m) * unit (sh p) +
                num 524288 * sh b * unit (sh K) * slackSum k (sh a) (sh b) (sh tp) (sh tn) (sh den))
              D₁ := .impE Prf.hyp1 hkN
        have hu3 : Δ' ⊢[PRAAx] le (num 3) (v (succ k)) := v_ge_three (sh K) (sh N) k hNK0.wk.wk hkN
        have hstep := case1_step_ge_two k (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) (sh A) (sh z)
          h2k hb0.wk.wk hd0.wk.wk hab0.wk.wk hlo0.wk.wk hgam0.wk.wk hp70.wk.wk hK0.wk.wk hz0.wk.wk hu3
        have hD₁ : Δ' ⊢[PRAAx] le one D₁ :=
          positive_product _ _
            (positive_product _ _ (positive_product (num 524288) (sh b) (Common.one_le_succ (num 524287)) hb0.wk.wk)
              (unit_positive (sh K)))
            (unit_positive (sh p))
        have htri := distance_triangle_same _ _ _ _ _ D₁ hD₁ hstep ih
        have h_vk_v2 : Δ' ⊢[PRAAx] le (v k) (v two) := rw_anti (sh K) one two h2k
        have h_vsk_vk : Δ' ⊢[PRAAx] le (v (succ k)) (v k) := rw_anti (sh K) one two (le_succ_self k)
        exact distance_congr (.eqRefl _) (.eqRefl _)
          (case1_step_rad_eq (sh a) (sh b) (unit (sh K)) (unit (sh p)) (v two) (v k) (v (succ k))
            (slackSum k (sh a) (sh b) (sh tp) (sh tn) (sh den))
            (slackSum (succ k) (sh a) (sh b) (sh tp) (sh tn) (sh den))
            (stepSlack k (sh a) (sh b) (sh tp) (sh tn) (sh den)) m
            (eq_add_of_le h_vk_v2) (eq_add_of_le h_vsk_vk) (eq_add_of_le (le_trans h_vsk_vk h_vk_v2))
            (slackSum_succ k (sh a) (sh b) (sh tp) (sh tn) (sh den)))
          (.eqRefl _) htri
    have eN := eq_add_of_le hN2
    have eN2 : Δ ⊢[PRAAx] succ (succ (monus N two)) ≐ N :=
      (show Δ ⊢[PRAAx] succ (succ (monus N two)) ≐ two + monus N two by apply deriveNat; ipra_simps; ring).eqTrans eN.eqSymm
    have hinst : Δ ⊢[PRAAx]
        distanceBounded
          (baseRegularized (succ (succ (monus N two))) K p a b tp tn den A z)
          (coordinate a b tp tn den)
          (a * (num 150280 * unit K + num 394485 * monus (rootWeight K one two two) (rootWeight K one two (succ (succ (monus N two)))) +
              num 788970 * monus N two) * unit p +
            num 524288 * b * unit K * slackSum (succ (succ (monus N two))) a b tp tn den)
          (num 524288 * b * unit K * unit p) := by
      refine .impE ?_ (le_congr eN2.eqSymm (.eqRefl N) (le_refl N))
      simpa [sh, Fm.subst_imp, subst_le, GaussianRationalMetric.subst_distanceBounded,
        subst_baseRegularized, subst_coordinate, subst_slackSum, subst_unit, subst_rootWeight,
        PTm.subst_add, PTm.subst_mul, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero, PTm.subst_num, one, two] using all.allE (monus N two)
    have hrw := rootWeight_congr (Γ := Δ) K one two eN2
    have hes := slackSum_congr (Γ := Δ) a b tp tn den eN2
    have hmain : Δ ⊢[PRAAx] distanceBounded (baseRegularized N K p a b tp tn den A z) (coordinate a b tp tn den)
        (a * (num 150280 * unit K + num 394485 * monus (rootWeight K one two two) (rootWeight K one two N) +
            num 788970 * monus N two) * unit p +
          num 524288 * b * unit K * slackSum N a b tp tn den)
        (num 524288 * b * unit K * unit p) := by
      have eqR : Δ ⊢[PRAAx]
          a * (num 150280 * unit K + num 394485 * monus (rootWeight K one two two) (rootWeight K one two (succ (succ (monus N two)))) +
              num 788970 * monus N two) * unit p +
            num 524288 * b * unit K * slackSum (succ (succ (monus N two))) a b tp tn den ≐
          a * (num 150280 * unit K + num 394485 * monus (rootWeight K one two two) (rootWeight K one two N) +
              num 788970 * monus N two) * unit p +
            num 524288 * b * unit K * slackSum N a b tp tn den := by
        have hv : Δ ⊢[PRAAx] monus (rootWeight K one two two) (rootWeight K one two (succ (succ (monus N two)))) ≐
            monus (rootWeight K one two two) (rootWeight K one two N) :=
          congrMonus (.eqRefl _) hrw
        have e1 := natEq hv
        have e2 := natEq hes
        apply deriveNat; ipra_simps; rw [e1, e2]
      exact distance_congr (baseRegularized_congr K p a b tp tn den A z eN2) (.eqRefl _) eqR (.eqRefl _) hinst
    have hD : Δ ⊢[PRAAx] le one (num 524288 * b * unit K * unit p) :=
      positive_product _ _
        (positive_product _ _ (positive_product (num 524288) b (Common.one_le_succ (num 524287)) hb.wk) (unit_positive K))
        (unit_positive p)
    have h16b : Δ ⊢[PRAAx] le one (num 16 * b) := positive_product (num 16) b (Common.one_le_succ (num 15)) hb.wk
    refine distance_radius_mono _ _ _ _ _ _ hD h16b ?_ hmain
    have h1 : Δ ⊢[PRAAx] le (num 4 * monus (rootWeight K one two two) (rootWeight K one two N)) (num 3 * unit K) :=
      by ipra_le sl (v_two_bound (Γ := Δ) K) + 4 * sl (Common.monus_le_self (rootWeight K one two two) (rootWeight K one two N))
    have h2 : Δ ⊢[PRAAx] le (num 128 * monus N two) (unit K) := by
      ipra_le sl hKU.wk + 128 * sl (Common.monus_le_self N two)
    have h_inner : Δ ⊢[PRAAx] le
        (num 158472 * unit K + num 394485 * monus (rootWeight K one two two) (rootWeight K one two N) +
          num 788970 * monus N two)
        (num 491520 * unit K) :=
      Common.mul_cancel_le (Common.one_le_succ (num 127)) (by
        ipra_le 12623520 * sl h1 + 788970 * sl h2 + 3970614 * sl (zero_le (unit K)))
    have h_slack : Δ ⊢[PRAAx] le (num 64 * b * slackSum N a b tp tn den) (a * unit p) := by
      ipra_le sl hps.wk + sl ha1.wk * sl (zero_le (unit p))
    ipra_le 16 * sl (zero_le a) * sl (zero_le b) * sl (zero_le (unit p)) * sl h_inner +
      131072 * sl (zero_le b) * sl (zero_le (unit K)) * sl h_slack

/-! ## Section 6: Combined unconditional `1/32` low-ordinate lower bound -/

theorem rawCorrected_low_ordinate_lower (N K p a b tp tn den A z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hlo : Γ ⊢[PRAAx] le b (two * a)) (hhi : Γ ⊢[PRAAx] le a (two * b))
    (hgam : Γ ⊢[PRAAx] le (num 16 * ad tp tn) den)
    (hp : Γ ⊢[PRAAx] le (lowOrdinatePhaseClock N a b tp tn den) p)
    (hK : Γ ⊢[PRAAx] le (lowOrdinateWeightClock N p b) K)
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tp tn den) :
    Γ ⊢[PRAAx] lower (rawCorrected N one K p a b tp tn den A z) one (num 32) := by
  have hpExt := phase_clock_extract N a b tp tn den p hp
  have hKExt := weight_clock_extract N p b K hK
  have ha1 : Γ ⊢[PRAAx] le one a := by
    ipra_cases (zero_or_succ a) as [ha0, has] with [hb, hlo]
    · refine .botE _ (not_succ_le_self zero _ ?_)
      have e := natEq ha0
      ipra_le sl hb + sl hlo with 2 * e
    · exact Order.zero_lt_of_eq_succ has
  have hErr : Γ ⊢[PRAAx] distanceBounded (baseRegularized N K p a b tp tn den A z) (coordinate a b tp tn den)
      (num 15 * a) (num 16 * b) := by
    ipra_cases (le_total a b) as [hab, hba]
    · exact case1_lower_error N K p a b tp tn den A z hN.wk hb.wk hd.wk hab hlo.wk hgam.wk
        hpExt.andE₁.wk hpExt.andE₂.wk hKExt.andE₁.wk hKExt.andE₂.wk hz.wk
    · exact case2_lower_error N K p a b tp tn den A z hN.wk hb.wk hd.wk hba hhi.wk hgam.wk
        hpExt.andE₁.wk hpExt.andE₂.wk hKExt.andE₁.wk hz.wk
  have h16b : Γ ⊢[PRAAx] le one (num 16 * b) := positive_product (num 16) b (Common.one_le_succ (num 15)) hb
  have hErrRaw := distance_symmetric _ _ _ _ h16b
    (distance_congr (rawCorrected_modulus_one N K p a b tp tn den A z).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) hErr)
  have hRef0 := coordinate_lower a b tp tn den hb hd
  have hRef := lower_weaken (coordinate a b tp tn den) (a + num 15 * a) (num 16 * b) a b h16b hb (by ipra_le!) hRef0
  have hLow := lower_after_error (coordinate a b tp tn den) (rawCorrected N one K p a b tp tn den A z)
    a (num 15 * a) (num 16 * b) (by ipra_le 15 * sl ha1 + 14) h16b hRef hErrRaw
  exact lower_weaken _ one (num 32) a (num 16 * b) (Common.one_le_succ (num 31)) h16b
    (by ipra_le 16 * sl hlo) hLow

#print axioms rawCorrected_modulus_one
#print axioms baseRegularized_one
#print axioms coordinate_lower
#print axioms rootWeight_le_half
#print axioms v_two_bound
#print axioms v_ge_three
#print axioms v_telescope_step
#print axioms rawCorrected_low_ordinate_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
