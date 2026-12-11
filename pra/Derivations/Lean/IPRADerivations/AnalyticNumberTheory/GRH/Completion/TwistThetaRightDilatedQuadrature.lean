import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightDilatedCommonClock
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! The finite column after change of variables and extraction of its Dirichlet power. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightDilatedQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re subst_re)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (subst_radiusPoint)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open TwistThetaGaussianParityVariation (subst_sample)
open TwistThetaRightDilatedCell (weightClock imageClock cell_dilation)
open TwistThetaRightDilatedCommonClock (coefficient timeCell coefficient_retime)
open TwistThetaRightNamedKernel (named_at namedData namedQuadrature subst_namedData)
open TwistThetaRightPhase (subst_rawPhase)
open TwistThetaRightTimeKernel (kernelData)
open TwistThetaRightWeightScaling (weightedPowerData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_timeCell {m : ℕ} (σ : Fin n → PTm m) (i k V j p z r w B : PTm n) :
    Syn.subst σ (timeCell i k V j p z r w B) =
      timeCell (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ V) (Syn.subst σ j)
        (Syn.subst σ p) (Syn.subst σ z) (Syn.subst σ r) (Syn.subst σ w) (Syn.subst σ B) := by
  simp only [timeCell, weightClock, imageClock, weightedPowerData, GaussianRationalHorner.subst_qmul,
    GaussianFastValueCut.subst_exponent, GaussianNameArithmetic.subst_multiplyModulus,
    GaussianNameArithmetic.subst_multiplyData, GaussianEulerIntegrandName.subst_powerData,
    subst_shifted, subst_radiusPoint, subst_rawPhase, subst_sample, one, PTm.subst_succ, PTm.subst_mul, PTm.subst_zero]

private theorem subst_coefficient {m : ℕ} (σ : Fin n → PTm m) (k r w B : PTm n) :
    Syn.subst σ (coefficient k r w B) =
      coefficient (Syn.subst σ k) (Syn.subst σ r) (Syn.subst σ w) (Syn.subst σ B) := by
  simp only [coefficient, subst_rawPhase, subst_shifted, PTm.subst_succ, one, PTm.subst_succ, PTm.subst_zero]

def dilatedBody : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  let d := sndT c
  timeCell (var 0) (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (fstT (fstT d)) (sndT (fstT d)) (sndT d)

def dilatedQuadrature (H k V j p z r w B : PTm n) : PTm n :=
  sum dilatedBody H (namedData k V j p z r w B)

theorem time_at (i k V j p z r w B : PTm n) :
    Γ ⊢[PRAAx] inst2 dilatedBody i (namedData k V j p z r w B) ≐
      timeCell i k V j p z r w B := by
  let data := namedData k V j p z r w B
  let a := fstT data
  let b := fstT (sndT data)
  let c := sndT (sndT data)
  let d := sndT c
  have ha : Γ ⊢[PRAAx] a ≐ pairT k V := by
    unfold a data
    ipra_pair_simp using [namedData, kernelData]
  have hb : Γ ⊢[PRAAx] b ≐ pairT j p := by
    unfold b data
    ipra_pair_simp using [namedData, kernelData]
  have hc : Γ ⊢[PRAAx] c ≐ pairT z (pairT (pairT r w) B) := by
    unfold c data
    ipra_pair_simp using [namedData, kernelData]
  have hd : Γ ⊢[PRAAx] d ≐ pairT (pairT r w) B := (congrSndT hc).eqTrans (snd_pair _ _)
  have he := (congrFstT hd).eqTrans (fst_pair _ _)
  simp only [dilatedBody, inst2, subst_timeCell, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (timeCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))
    with [Prf.eqRefl i, (congrFstT ha).eqTrans (fst_pair _ _),
      (congrSndT ha).eqTrans (snd_pair _ _), (congrFstT hb).eqTrans (fst_pair _ _),
      (congrSndT hb).eqTrans (snd_pair _ _), (congrFstT hc).eqTrans (fst_pair _ _),
      (congrFstT he).eqTrans (fst_pair _ _), (congrSndT he).eqTrans (snd_pair _ _),
      (congrSndT hd).eqTrans (snd_pair _ _)] using [subst_timeCell]

/-- One reciprocal Dirichlet factor can be pulled out of the actual
finite column after dilation, with a uniform sum of the clock errors. -/
theorem dilation_of_quadrature (H k V j p z r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] distanceBounded (namedQuadrature H k V j p z r w B)
      (qmul (coefficient k r w B) (dilatedQuadrature H k V j p z r w B))
      (H*((two+two*V)*V+(succ k*(two*V+num 11*(H*succ k)))*two)) ((V*V)*unit r) := by
  have hD : Γ ⊢[PRAAx] le one ((V*V)*unit r) := by
    ipra_pos with [hV, unit_positive (Γ := Γ) r]
  ipra_qsum_dist [hi] with [hB, hV, hj, hw, hD]
    using [namedQuadrature, dilatedQuadrature, subst_namedData, subst_coefficient, subst_re, subst_unit]
  ipra_scope i sh Δ
  let V' := sh V
  let k' := sh k
  let K := succ k'
  let r' := sh r
  let H' := sh H
  have hShort := positive_product _ _ hV (unit_positive r')
  have point := cell_dilation i k' V' (sh j) (sh p) (sh z) r' (sh w) (sh B) hB hV hj
  have first := distance_radius_mono _ _ _ _ ((two+two*V')*V') ((V'*V')*unit r') hShort hD
    (le_congr (.eqRefl _) (by dsimp only [V', r', sh, Syn.shift]; ipra_ring) (le_refl _)) point
  have clock := coefficient_retime i k' V' (sh j) (sh p) (sh z) r' (sh w) (sh B) hB hV hj hw
  have upper : Δ ⊢[PRAAx] le (succ i*K) (H'*K) := mul_le_mul_right K hi
  have allowance := mul_le_mul_right two (mul_le_mul_left K
    (add_le_add₂ (le_refl (two*V')) (mul_le_mul_left (num 11) upper)))
  have second := distance_radius_mono_same hD allowance clock
  have near := distance_triangle_same _ _ _ _ _ _ hD first second
  exact distance_congr (named_at i k' V' (sh j) (sh p) (sh z) r' (sh w) (sh B)).eqSymm
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
      (time_at i k' V' (sh j) (sh p) (sh z) r' (sh w) (sh B)).eqSymm) (.eqRefl _) (.eqRefl _) near

#print axioms dilation_of_quadrature

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightDilatedQuadrature
