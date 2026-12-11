import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaAmplitudes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMaskedPairs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalPairOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTimeEnvelope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistNonsquareReciprocalMajorant
import IPRADerivations.Analysis.Names.Rates.Order.GaussianNamedPaddedMajorant
import IPRADerivations.Core.OrderTactics

/-! For a nonsquare theta pair, the native reciprocal order and its sample
discrepancy give a positive row majorant with a common time radius. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalNonsquareRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNamedPaddedMajorant (productClock dominated_timed_at timed_pad_radius)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianEulerPositiveScalingConstant (inverseF inverseData inverse_regular)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalAxisMajorant (dominates dominates_congr zero_dominated rows)
open GaussianPositiveRealArithmetic (positive positive_from_representation positive_multiply positive_term)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at)
open GaussianRationalDistanceOrder (distance_congr)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes pair_amplitudes)
open TwistThetaOriginalCoefficients (originalBody originalData)
open TwistThetaOriginalPairOrder (original_pair_order)
open TwistThetaCharacterFold (pairWeight)
open TwistThetaMaskedPairs (timedRows timed_pair_at nonsquareRows nonsquare_at)
open Riemann.ZeroTest (selectAt_of_eq_zero selectAt_of_eq_succ)
open TwistThetaTimeEnvelope (timeData lateTimeNumerator lateTimeDenominator late_time_radius
  subst_lateTimeNumerator subst_lateTimeDenominator)
open TwistSquarePairIndex (leftIndex rightIndex squareBit square_cases)
open TwistNonsquareReciprocalMajorant (majorantRows majorantData majorant_at uniform_row_error positive_rows)
open TwistNonsquareReciprocalSample (clock discrepancy original_at theta_parameter_read rowAllowance)
open TwistNonsquareReciprocalBudget (rawProductRows rawProductData positiveProductRows positiveProductData product_row_majorized)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceParam (N T U V x : PTm n) : PTm n :=
  pairT N (pairT N (pairT (radiusPoint U V) (pairT (T*T) x)))

ipra_subst sourceParam

def targetParam (N T k U V p₀ pᵣ : PTm n) : PTm n :=
  pairT (radiusPoint (lateTimeNumerator p₀ k U V*(two*succ (two*k)*(T*T)))
    (lateTimeDenominator p₀ k U V)) (majorantData pᵣ k N)

@[simp] theorem subst_targetParam {m : ℕ} (σ : Fin n → PTm m) (N T k U V p₀ pᵣ : PTm n) :
    Syn.subst σ (targetParam N T k U V p₀ pᵣ) =
      targetParam (Syn.subst σ N) (Syn.subst σ T) (Syn.subst σ k) (Syn.subst σ U)
        (Syn.subst σ V) (Syn.subst σ p₀) (Syn.subst σ pᵣ) := by
  unfold targetParam
  simp only [subst_pairT, GaussianDominantPairAlgebra.subst_radiusPoint, subst_lateTimeDenominator,
    TwistNonsquareReciprocalMajorant.subst_majorantData]
  simp only [PTm.subst_mul, subst_lateTimeNumerator, PTm.subst_succ, two, one, PTm.subst_zero]

theorem nonsquare_pair (f : PTm 2) (N T U V j p x z k p₀ pᵣ i : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (scale : Γ ⊢[PRAAx] le V (T*U)) (hj : Γ ⊢[PRAAx] le j one)
    (hi : Γ ⊢[PRAAx] lt i (N*N)) (bit : Γ ⊢[PRAAx] squareBit N i ≐ zero)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] dominates
      (qmul (radiusPoint U V) (pairWeight (originalBody f) N (T*T) i (originalData U V j p x z)))
      (inst2 (multiplyBody majorantRows) i (targetParam N T k U V p₀ pᵣ)) := by
  let a := leftIndex N i
  let b := rightIndex N i
  let xd := timeData k U V
  let yd := inverseData (radiusNumerator (succ (two*k))) (two*k) (a*b) one
  let t := productClock inverseF inverseF xd yd p₀ pᵣ
  let M := lateTimeNumerator p₀ k U V
  let H := lateTimeDenominator p₀ k U V
  let L := two*succ (two*k)*(T*T)
  let J := discrepancy k N
  let v := inst2 rawProductRows i (rawProductData pᵣ k N)
  let q := inst2 positiveProductRows i (positiveProductData pᵣ k N)
  ipra_rcases (pair_amplitudes f N x i hN hi coef) as ⟨left, right⟩
  ipra_rcases (original_pair_order f N T i U V j p x z k hk hV scale hj left right)
    as ⟨hD, pairBound, _square, nonsquare⟩
  have hProduct := Common.pos_of_one_le (le_trans hV scale)
  have hU := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul hProduct (.eqRefl (T*U)))
  have hT := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul hProduct (mul_comm T U))
  have hL : Γ ⊢[PRAAx] le one L := by ipra_pos with [hT] using [L]
  have hK : Γ ⊢[PRAAx] le one k := by ipra_le! with [hk]
  have hAB : Γ ⊢[PRAAx] le one (a*b) := by ipra_pos using [a, b, leftIndex, rightIndex]
  have reg := inverse_regular (radiusNumerator (succ (two*k))) (two*k) (a*b) one
    (.andI (Common.one_le_two_mul k hK) (.andI hAB (le_refl one)))
  have later : Γ ⊢[PRAAx] le p₀ t := le_trans (le_add_right _ _) (le_add_right _ _)
  ipra_rcases (late_time_radius p₀ t k U V hk hU hV later) as ⟨hH, timePays, time⟩
  have read := (original_at pᵣ k N i).eqTrans
    (congrAp2 inverseF (.eqRefl pᵣ) (theta_parameter_read k (a*b) hK).eqSymm)
  have near := distance_congr read (.eqRefl v) (.eqRefl J) (.eqRefl (unit pᵣ))
    (uniform_row_error pᵣ k N i hK hi)
  have bound := dominated_timed_at inverseF inverseF xd yd _ v q _ _ L J M H p₀ pᵣ
    hD hL hH timePays reg time pairBound (nonsquare.impE bit) near (product_row_majorized pᵣ k N i hK)
  have scalar := timed_pad_radius q M H L (J+num 3) (unit pᵣ) hH
  have target := (multiply_body_at (Γ := Γ) majorantRows (radiusPoint (M*L) H) i (majorantData pᵣ k N)).eqTrans
    (qmul_congr (.eqRefl _) (majorant_at pᵣ k N i))
  exact dominates_congr (.eqRefl _) (scalar.eqTrans target.eqSymm) bound

theorem nonsquare_row (f : PTm 2) (N T U V j p x z k p₀ pᵣ i : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (scale : Γ ⊢[PRAAx] le V (T*U)) (hj : Γ ⊢[PRAAx] le j one)
    (hi : Γ ⊢[PRAAx] lt i (N*N)) (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] dominates
      (inst2 (nonsquareRows (timedRows (originalBody f))) i
        (sourceParam N T U V (originalData U V j p x z)))
      (inst2 (multiplyBody majorantRows) i (targetParam N T k U V p₀ pᵣ)) := by
  let g := originalBody f
  let x₀ := originalData U V j p x z
  let S := radiusPoint U V
  let d := pairT N (pairT S (pairT (T*T) x₀))
  let M := lateTimeNumerator p₀ k U V
  let H := lateTimeDenominator p₀ k U V
  let L := two*succ (two*k)*(T*T)
  ipra_cases (square_cases N i) as [square, nonsquare] with [hk, hN, hV, scale, hj, hi, coef]
  · have read := (nonsquare_at (timedRows g) N d i).eqTrans (selectAt_of_eq_succ _ _ square)
    have hK := le_trans Common.one_le_two hk
    have hU := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul
      (Common.pos_of_one_le (le_trans hV scale)) (.eqRefl (T*U)))
    have hH := (late_time_radius p₀ p₀ k U V hk hU hV (le_refl p₀)).andE₁
    have pS := positive_from_representation (radiusPoint (M*L) H) _ H
      (GaussianRationalHorner.ofGaussian_canonical _ _ hH) hH (radius_represents _ _ hH)
    have pB := positive_term majorantRows (N*N) (majorantData pᵣ k N) i (positive_rows pᵣ k N hK) hi
    exact dominates_congr read.eqSymm (multiply_body_at majorantRows _ i (majorantData pᵣ k N)).eqSymm
      (zero_dominated _ (positive_multiply _ _ pS pB))
  · have read := (nonsquare_at (timedRows g) N d i).eqTrans (selectAt_of_eq_zero _ _ nonsquare)
    exact dominates_congr (read.eqTrans (timed_pair_at g N (T*T) i x₀ S)).eqSymm (.eqRefl _)
      (nonsquare_pair f N T U V j p x z k p₀ pᵣ i hk hN hV scale hj hi nonsquare coef)

theorem nonsquare_rows (f : PTm 2) (N T U V j p x z k p₀ q : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (scale : Γ ⊢[PRAAx] le V (T*U)) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    let pᵣ := clock k N q
    Γ ⊢[PRAAx] rows (nonsquareRows (timedRows (originalBody f))) (multiplyBody majorantRows) (N*N)
      (sourceParam N T U V (originalData U V j p x z)) (targetParam N T k U V p₀ pᵣ) := by
  intro pᵣ
  ipra_enter [hi] with [hk, hN, hV, scale, hj, coef]
    using [subst_sourceParam, subst_targetParam, subst_unitAmplitudes]
  exact nonsquare_row f (Syn.shift N) (Syn.shift T) (Syn.shift U) (Syn.shift V) (Syn.shift j)
    (Syn.shift p) (Syn.shift x) (Syn.shift z) (Syn.shift k) (Syn.shift p₀) (Syn.shift pᵣ) (var 0)
    hk hN hV scale hj hi coef

#print axioms nonsquare_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalNonsquareRows
