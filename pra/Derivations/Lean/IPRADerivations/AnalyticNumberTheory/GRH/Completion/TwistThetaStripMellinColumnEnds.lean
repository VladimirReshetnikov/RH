import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaHighTimeNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaLowTimeNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMellinDilation
import IPRADerivations.Analysis.Euler.PositiveAxis.LowerBounds.LowTime.GaussianEulerLowTimePowerBound

/-! Bounds for the omitted ends of the literal ordinary Mellin columns.
The odd Gaussian's extra time factor controls the low endpoint. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMellinColumnEnds

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn scaled_tail_bound_on)
open TwistThetaGammaHighTimeNorm (high_weight_norm)
open TwistThetaGammaLowTimeNorm (parity_one_time_cap)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaRightGaussianBounds (sample_bounds)
open TwistThetaRightNamedKernel (namedCell namedBody namedData namedQuadrature named_at subst_namedData)
open TwistThetaRightPhase (rawPhase)
open TwistThetaStripMellinDilation (namedSuffix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem head_cell (i k V p z r w R B : PTm n)
    (src : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (hV : Γ ⊢[PRAAx] le one V) (small : Γ ⊢[PRAAx] le (succ i) V) :
    Γ ⊢[PRAAx] bounded (namedCell i k V one p z r w B) (two*succ k) V := by
  let a := succ i
  let K := succ k
  let U := unit r
  let m := radiusPoint one V
  let u := rawPhase r (shifted w B) B a V
  let v := sample (K*a) V one z p
  have ha : Γ ⊢[PRAAx] le one a := Common.one_le_succ i
  have hU := unit_positive (Γ := Γ) r
  have time : Γ ⊢[PRAAx] GaussianEulerLowerPowerOrder.source (shifted w B) R B two a V :=
    .andI src (.andI (.andI ha hV) small)
  have hAU := positive_product a U ha hU
  have orig := GaussianEulerLowTimePowerBound.original_power_bound r (shifted w B) R B two a V time
  have power : Γ ⊢[PRAAx] bounded u (two*V) a := by
    have low : Γ ⊢[PRAAx] le a (V*U) :=
      le_trans small (le_congr (one_mul V) (mul_comm U V) (mul_le_mul_right V hU))
    have paid := add_le_add_left (V*U) low
    have payment : Γ ⊢[PRAAx] le ((V*U+a)*a) ((two*V)*(a*U)) :=
      le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right a paid)
    exact bounded_radius_mono _ _ _ _ _ hAU ha payment orig
  have theta := parity_one_time_cap (K*a) V z p hV
  have weighted := bounded_product m u one V (two*V) a hV ha (radius_bounded one V hV) power
  have raw := bounded_product (qmul m u) v (one*(two*V)) (V*a) (K*a) V (positive_product V a hV ha) hV weighted theta
  have cleared : Γ ⊢[PRAAx] ((one*(two*V))*(K*a))*V ≐ (two*K)*((V*a)*V) := by ipra_ring
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ (positive_product V a hV ha) hV) hV
    (le_congr cleared.eqSymm (.eqRefl _) (le_refl _)) raw

/-- The original odd column head has total mass at most twice its
dilated cutoff, uniformly in the complex strip parameter. -/
theorem ordinary_column_head (L k V p z r w R B : PTm n)
    (src : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (hV : Γ ⊢[PRAAx] le one V) (small : Γ ⊢[PRAAx] le L V) :
    Γ ⊢[PRAAx] bounded (namedQuadrature L k V one p z r w B) (L*(two*succ k)) V := by
  ipra_qsum_bound [hi] with [src,hV,small]
    using [namedQuadrature,subst_namedData,GaussianEulerLowerPowerCoefficients.subst_source,subst_shifted]
  ipra_scope i sh Δ
  exact bound_congr (named_at i (sh k) (sh V) one (sh p) (sh z) (sh r) (sh w) (sh B)).eqSymm
    (.eqRefl _) (.eqRefl _) (head_cell i (sh k) (sh V) (sh p) (sh z) (sh r) (sh w) (sh R) (sh B)
      src hV (le_trans hi small))

private theorem tail_cell (i k V j p z r w R B : PTm n)
    (hj : Γ ⊢[PRAAx] le j one)
    (hR : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (hV : Γ ⊢[PRAAx] le one V) (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B))
    (above : Γ ⊢[PRAAx] le V (succ i)) :
    Γ ⊢[PRAAx] bounded (namedCell i k V j p z r w B) (num 13*V) (pw (succ k) (num 3)*(succ i*succ i)) := by
  let a := succ i
  let K := succ k
  let m := radiusPoint one V
  let u := rawPhase r (shifted w B) B a V
  let v := sample (K*a) V j z p
  have ha : Γ ⊢[PRAAx] le one a := Common.one_le_succ i
  have hK : Γ ⊢[PRAAx] le one K := Common.one_le_succ k
  have hVV := positive_product V V hV hV
  have hArg := positive_product K a hK ha
  have hCube := pw_one_le hArg (num 3)
  have phase := high_weight_norm r w R B a V hR ha hV right above
  have theta := (sample_bounds (K*a) V j z p hArg hV hj).andE₂
  have weighted := bounded_product m u one V (num 13*a) V hV hV (radius_bounded one V hV) phase
  have raw := bounded_product (qmul m u) v (one*(num 13*a)) (V*V) (pw V (num 3))
    (pw (K*a) (num 3)) hVV hCube weighted theta
  have den := positive_product _ _ (pw_one_le hK (num 3)) (positive_product a a ha ha)
  have cleared : Γ ⊢[PRAAx] (one*(num 13*a))*pw V (num 3)*(pw K (num 3)*(a*a)) ≐
      (num 13*V)*((V*V)*pw (K*a) (num 3)) := by ipra_pow_eq
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hVV hCube) den
    (le_congr cleared.eqSymm (.eqRefl _) (le_refl _)) raw

/-- The tail at either parity is bounded by the reciprocal cutoff and
inverse cube of the coefficient index. -/
theorem column_tail (L M k V j p z r w R B : PTm n)
    (hj : Γ ⊢[PRAAx] le j one)
    (hR : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (hV : Γ ⊢[PRAAx] le one V) (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B))
    (above : Γ ⊢[PRAAx] le V L) :
    Γ ⊢[PRAAx] bounded (namedSuffix L M k V j p z r w B) (num 13*V) (pw (succ k) (num 3)*L) := by
  have hL := le_trans hV above
  have hK : Γ ⊢[PRAAx] le one (pw (succ k) (num 3)) := pw_one_le (Common.one_le_succ k) _
  apply scaled_tail_bound_on _ _ _ _ _ _ hL hK
  unfold scaledRowsBoundedOn
  ipra_enter [hi] with [hj,hR,hV,right,above] using [subst_namedData,
    GaussianEulerUpperPowerCoefficients.subst_source, ComplexLogarithmRemainder.subst_re]
  ipra_scope i sh Δ
  let q := sh L+i
  let y := namedData (sh k) (sh V) (sh j) (sh p) (sh z) (sh r) (sh w) (sh B)
  have late : Δ ⊢[PRAAx] le (sh V) (succ q) :=
    le_trans (le_trans above (le_add_right (sh L) i)) (le_succ_self q)
  have row := (inst2_offB_pair (Γ := Δ) namedBody i (sh L) y).eqTrans
    (named_at q (sh k) (sh V) (sh j) (sh p) (sh z) (sh r) (sh w) (sh B))
  exact bound_congr row.eqSymm (.eqRefl _) (.eqRefl _)
    (tail_cell q (sh k) (sh V) (sh j) (sh p) (sh z) (sh r) (sh w) (sh R) (sh B) hj hR hV right late)

/-- The ordinary column tail is bounded by the reciprocal cutoff and
inverse cube of the coefficient index. -/
theorem ordinary_column_tail (L M k V p z r w R B : PTm n)
    (hR : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (hV : Γ ⊢[PRAAx] le one V) (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B))
    (above : Γ ⊢[PRAAx] le V L) :
    Γ ⊢[PRAAx] bounded (namedSuffix L M k V one p z r w B) (num 13*V) (pw (succ k) (num 3)*L) :=
  column_tail L M k V one p z r w R B (le_refl one) hR hV right above

#print axioms column_tail
#print axioms ordinary_column_head
#print axioms ordinary_column_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMellinColumnEnds
