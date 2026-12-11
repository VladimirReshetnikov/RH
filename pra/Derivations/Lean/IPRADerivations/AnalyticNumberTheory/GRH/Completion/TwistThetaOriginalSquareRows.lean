import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalPairOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMaskedPairs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaAmplitudes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTimeEnvelope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareReciprocalMajorant
import IPRADerivations.Analysis.Names.Rates.Order.GaussianNamedPaddedMajorant

/-!
# Pointwise time-scaled majorants of the original square theta rows

The square mask is read at its occupied factor-box address. The
reciprocal time radius is common to every row, and the padded
four-factor surrogate pays all reciprocal observation allowances.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalSquareRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNamedPaddedMajorant (productClock dominated_timed_at timed_pad_radius)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianEulerPositiveScalingConstant (inverseF inverseData inverse_regular)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalAxisMajorant (dominates dominates_congr zero_dominated rows row_at)
open GaussianPositiveRealArithmetic (positive positive_from_representation positive_multiply positive_term)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at)
open TwistThetaOriginalCoefficients (originalBody originalData)
open TwistThetaOriginalPairOrder (original_pair_order)
open TwistThetaMaskedPairs (timedRows timed_pair_at)
open TwistThetaAmplitudes (unitAmplitudes pair_amplitudes subst_unitAmplitudes)
open TwistThetaTimeEnvelope (timeData timeSample timeMajorant timeNumerator timeDenominator time_radius
  lateTimeNumerator lateTimeDenominator late_time_radius)
open TwistSquarePairBox (boxSize subst_boxSize)
open TwistSquarePairIndex (pairSize backward leftIndex rightIndex subst_pairSize subst_backward occupied_address)
open TwistSquarePairReindex (boxRows box_empty)
open TwistSquareFactorBoxSurrogate (occupied_pair_at)
open TwistSquareBoxSampleError (surrogateParam)
open TwistSquareReciprocalMajorant (single_row_error singleDiscrepancy surrogateRows productMajorant
  productMajorantData surrogate_dominated boxParam rowAllowance majorantRows)
open GaussianRationalPositivePadding (padded_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceParam (N T U V x : PTm n) : PTm n :=
  pairT N (pairT N (pairT (radiusPoint U V) (pairT (T*T) x)))

def targetParam (N T k U V p₀ pᵣ : PTm n) : PTm n :=
  pairT (radiusPoint (lateTimeNumerator p₀ k U V*(T*T)) (lateTimeDenominator p₀ k U V)) (boxParam pᵣ k N)

ipra_subst sourceParam
ipra_subst targetParam [lateTimeNumerator, lateTimeDenominator, timeNumerator, timeDenominator,
  timeMajorant, timeSample, timeData, GaussianPositiveRealArithmetic.numerator, RationalSupMetric.numeratorOf, ZT.subst]

private theorem occupied_original (f : PTm 2) (N T U V j p x z k p₀ pᵣ r : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (scale : Γ ⊢[PRAAx] le V (T*U)) (hj : Γ ⊢[PRAAx] le j one)
    (hr : Γ ⊢[PRAAx] lt r (boxSize N)) (inside : Γ ⊢[PRAAx] lt (backward N r) (pairSize N))
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] dominates
      (inst2 (boxRows (timedRows (originalBody f))) r (sourceParam N T U V (originalData U V j p x z)))
      (inst2 (multiplyBody majorantRows) r (targetParam N T k U V p₀ pᵣ)) := by
  let i := backward N r
  let a := leftIndex N i
  let b := rightIndex N i
  let s := radiusPoint U V
  let X := originalData U V j p x z
  let g := originalBody f
  let d := pairT N (pairT s (pairT (T*T) X))
  let v := inst2 surrogateRows r (pairT N (pairT N (surrogateParam pᵣ k N)))
  let w := inst2 productMajorant r (productMajorantData pᵣ k N)
  let A := singleDiscrepancy k N
  let M := lateTimeNumerator p₀ k U V
  let H := lateTimeDenominator p₀ k U V
  let L := T*T
  let xd := timeData k U V
  let yd := inverseData (radiusNumerator (k+two)) (two*k) (a*b) one
  let t := productClock inverseF inverseF xd yd p₀ pᵣ
  have amp := pair_amplitudes f N x i hN inside coef
  have order := original_pair_order f N T i U V j p x z k hk hV scale hj amp.andE₁ amp.andE₂
  have bit := (occupied_address N r hN hr inside).andE₁
  have hold := order.andE₂.andE₂.andE₁.impE bit
  have hU := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans hV scale)) (.eqRefl (T*U)))
  have hT := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans hV scale)) (mul_comm T U))
  have hL : Γ ⊢[PRAAx] le one L := Common.one_le_mul T T hT hT
  have hK := Common.one_le_two_mul k (le_trans Common.one_le_two hk)
  have hAB := Common.one_le_mul (Γ := Γ) a b (Common.one_le_succ _) (Common.one_le_succ _)
  have reg := inverse_regular (radiusNumerator (k+two)) (two*k) (a*b) one
    (.andI hK (.andI hAB (le_refl one)))
  have timeLater : Γ ⊢[PRAAx] le p₀ t := le_trans (le_add_right _ _) (le_add_right _ _)
  have time := late_time_radius p₀ t k U V hk hU hV timeLater
  have hH := time.andE₁
  have timePays := time.andE₂.andE₁
  have near := single_row_error pᵣ k N r hk hN hr inside
  have hSur := row_at surrogateRows productMajorant (boxSize N) _ _ r (surrogate_dominated pᵣ k N hk hN) hr
  have h := dominated_timed_at inverseF inverseF xd yd _ v w _ _ L A M H p₀ pᵣ
    order.andE₁ hL hH timePays reg time.andE₂.andE₂ order.andE₂.andE₁ hold near hSur
  have source := (occupied_pair_at (timedRows g) N d r hN hr inside).eqTrans
    (timed_pair_at g N (T*T) i X s)
  have factor := timed_pad_radius w M H L (A+num 3) (unit pᵣ) hH
  have target := (multiply_body_at (Γ := Γ) majorantRows (radiusPoint (M*L) H) r (boxParam pᵣ k N)).eqTrans
    (qmul_congr (.eqRefl _) (padded_at productMajorant r (productMajorantData pᵣ k N) (rowAllowance k N) (unit pᵣ)))
  exact dominates_congr source.eqSymm (factor.eqTrans target.eqSymm) h

theorem square_rows (f : PTm 2) (N T U V j p x z k p₀ q : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (scale : Γ ⊢[PRAAx] le V (T*U)) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    let pᵣ := TwistSquareReciprocalMajorant.clock k N q
    Γ ⊢[PRAAx] rows (boxRows (timedRows (originalBody f))) (multiplyBody majorantRows) (boxSize N)
      (sourceParam N T U V (originalData U V j p x z)) (targetParam N T k U V p₀ pᵣ) := by
  intro pᵣ
  ipra_enter [hr] with [hk, hN, hV, scale, hj, coef]
    using [subst_sourceParam, subst_targetParam, subst_unitAmplitudes]
  let N' := Syn.shift N
  let T' := Syn.shift T
  let U' := Syn.shift U
  let V' := Syn.shift V
  let j' := Syn.shift j
  let p' := Syn.shift p
  let x' := Syn.shift x
  let z' := Syn.shift z
  let k' := Syn.shift k
  let P₀ := Syn.shift p₀
  let Pᵣ := Syn.shift pᵣ
  let i : PTm (n+1) := var 0
  ipra_cases (lt_or_le (backward N' i) (pairSize N')) as [inside, outside]
    with [hk, hN, hV, scale, hj, coef, hr]
  · exact occupied_original f N' T' U' V' j' p' x' z' k' P₀ Pᵣ i hk hN hV scale hj hr inside coef
  · let M := lateTimeNumerator P₀ k' U' V'
    let H := lateTimeDenominator P₀ k' U' V'
    let S := radiusPoint (M*(T'*T')) H
    let d := pairT N' (pairT (radiusPoint U' V') (pairT (T'*T') (originalData U' V' j' p' x' z')))
    have hU := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul
      (Common.pos_of_one_le (le_trans hV scale)) (.eqRefl (T'*U')))
    have dPos := (time_radius P₀ k' U' V' hk hU hV).andE₂.andE₁
    let Δ := le (pairSize N') (backward N' i) :: lt i (boxSize N') :: Γ.map Fm.shift
    have hH : Δ ⊢[PRAAx] le one H := positive_product _ _ dPos (unit_positive P₀)
    have pS : Δ ⊢[PRAAx] positive S := positive_from_representation _ _ H
      (GaussianRationalHorner.ofGaussian_canonical _ _ hH) hH (radius_represents _ _ hH)
    have pB := positive_term majorantRows (boxSize N') (boxParam Pᵣ k' N') i
      (TwistSquareReciprocalMajorant.positive_rows Pᵣ k' N' hk hN) hr
    exact dominates_congr (box_empty (timedRows (originalBody f)) N' d i outside).eqSymm
      (multiply_body_at majorantRows S i (boxParam Pᵣ k' N')).eqSymm
      (zero_dominated _ (positive_multiply _ _ pS pB))

#print axioms square_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalSquareRows
