import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTaylorMeanRows
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterDyadicRate

/-! Exact physical pole factor and decay of the original principal
boundary correction on a variable strict-right real ray. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalPoleCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open ComplexQuarticVariation (weightedPhase)
open CountedDiskPrincipalPoleCollar (polePoint)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radiusNumerator radiusPoint radius_represents)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical positive_product
  qadd qadd_canonical qadd_represents qmul qzero represents_congr zero_represents)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product bounded_product_one_left)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qzero_add qzero_canonical)
open GaussianRootAlgebra (equal_of_values re_add im_add re_zero im_zero)
open PrimeRemainderChartCenter (pole_point_eq_vertex)
open PrimeRemainderPrincipalRealDerivative (real_query)
open PrimeRemainderTaylorMeanRows (pole_shift_at_vertex)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorPoleCorrection (boundaryValue mean_bounded)
open PrincipalTaylorSharedObservation (rawCorrected)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterDyadicRate (gap weight)
open RawCharacterRightStripTail (weighted_phase_of_weight)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RightGridVertexTranslation (centered_vertex_represents vertexNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pole_factor_zero (J : PTm n) :
    Γ ⊢[PRAAx] regularizingFactor (anchor J) (polePoint J) ≐ qzero := by
  let A := anchor J
  let f := monus A one
  let z := centeredVertex J one zero one zero
  let w := radiusPoint f one
  let r := vertexNumerator J one zero one zero
  let s := radiusNumerator f
  have add := qadd_represents (Γ := Γ) w z s r one (le_refl one)
    (radius_represents f one (le_refl one)) (centered_vertex_represents J one zero one zero (le_refl one))
  have positive : Γ ⊢[PRAAx] le one A := anchor_positive J
  have amount := natEq (eq_add_of_le positive)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.add s r)
      ComplexLogarithmRemainder.zeroCode := by
    apply equal_of_values
    · rw [re_add,re_zero]
      dsimp only [s,r,vertexNumerator,radiusNumerator]
      rw [eval_re_code,eval_re_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      dsimp only [A,f] at amount ⊢
      linear_combination -amount
    · rw [im_add,im_zero]
      dsimp only [s,r,vertexNumerator,radiusNumerator]
      rw [eval_im_code,eval_im_code]
      simp only [ZT.toZ,ZT.ofNat]
      try ipra_simps
      ring
  have canceled : Γ ⊢[PRAAx] qadd w z ≐ qzero :=
    canonical_unique _ _ _ one (qadd_canonical _ _) qzero_canonical (le_refl _)
      (represents_congr (.eqRefl _) e (.eqRefl _) add) (zero_represents _)
  exact (qadd_congr (.eqRefl _) (pole_point_eq_vertex J)).eqTrans canceled

/-- The regularization factor has the exact physical value s−1
at the real argument s=1+g/b. -/
theorem regularizing_factor_at_real_point (J b g : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] regularizingFactor (anchor J) (centeredQuery J (b+g) b zero zero b) ≐ radiusPoint g b := by
  let x := radiusPoint (monus (anchor J) one) one
  let h := radiusPoint g b
  let z := polePoint J
  have first := (real_query (Γ := Γ) J b (b+g) hb).eqTrans (pole_shift_at_vertex J b g hb).eqSymm
  exact (qadd_congr (.eqRefl x) first).eqTrans ((qadd_associative x z h).eqSymm.eqTrans
    ((qadd_congr (pole_factor_zero J) (.eqRefl h)).eqTrans (qzero_add h (ofGaussian_canonical _ _ hb))))

/-- The literal corrected prefix uses the physical pole factor and keeps
its actual finite boundary value. -/
theorem corrected_prefix_at_real_point (q J N K p b g : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] rawCorrected N q K p (b+g) b zero zero b (anchor J) (centeredQuery J (b+g) b zero zero b) ≐
      qadd (qmul (radiusPoint g b) (rawHead N q K p (b+g) b zero zero b))
        (boundaryValue q N (weightedPhase K p (b+g) b zero zero b N)) := by
  let z := centeredQuery J (b+g) b zero zero b
  let H := rawHead N q K p (b+g) b zero zero b
  let E := radiusPoint (monus (anchor J) one) one
  let B := boundaryValue q N (weightedPhase K p (b+g) b zero zero b N)
  have add : Γ ⊢[PRAAx] qadd (qmul E H) (qmul z H) ≐ qmul (qadd E z) H :=
    (qadd_congr (qmul_commutative E H) (qmul_commutative z H)).eqTrans
      ((qmul_add H E z).eqSymm.eqTrans (qmul_commutative H (qadd E z)))
  exact qadd_congr (add.eqTrans (qmul_congr (regularizing_factor_at_real_point J b g hb) (.eqRefl H))) (.eqRefl B)

/-- The principal boundary correction decays at a fixed strict-right
gap, independently of the denominator of the rational argument. -/
theorem boundary_at_rate (q K p a b u v den R N t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hg : Γ ⊢[PRAAx] gap R a b) (hN : Γ ⊢[PRAAx] le (unit (t*R)) N) :
    Γ ⊢[PRAAx] bounded (boundaryValue q N (weightedPhase K p a b u v den N)) two (unit t) := by
  let E := N*unit t
  let H : PTm n := num 64
  let W := weightedPhase K p a b u v den N
  have hN' := le_trans (unit_positive (Γ := Γ) (t*R)) hN
  have ht := unit_positive (Γ := Γ) t
  have hH : Γ ⊢[PRAAx] le one H := Common.one_le_succ (num 63)
  have hE := positive_product _ _ hN' ht
  have hD := positive_product _ _ hE hH
  have w := weighted_phase_of_weight E K p N a b u v den hp hN' hE (weight t R K a b N hb hg hN) hd
  have wide := bounded_product _ _ _ _ _ _ (le_refl one) hD (radius_bounded N one (le_refl _)) w
  have main := bounded_product_one_left (positive_product _ _ (le_refl _) hD) (mean_bounded q hq) wide
  have pay : Γ ⊢[PRAAx] le ((one*(N*num 65))*unit t) (two*(one*(E*H))) :=
    le_congr (by ipra_ring) (by dsimp only [E,H]; ipra_ring)
      (mul_le_mul_right (N*unit t) (le_of_eq_add (d := num 63) (by ipra_ring) : Γ ⊢[PRAAx] le (num 65) (num 128)))
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ (le_refl _) hD) ht pay main

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalPoleCorrection
