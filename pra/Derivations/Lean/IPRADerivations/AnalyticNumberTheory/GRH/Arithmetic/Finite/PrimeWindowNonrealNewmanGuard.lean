import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedNonrealAxisCenter

/-! The nonreal branch combines the exact shifted Euler product with
logarithmic near-one growth and the original Horner derivative. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNonrealNewmanGuard

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq normSq_code)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_radius_mono_den distance_symmetric distance_triangle_same norm_from_distance_same)
open GaussianRationalHorner (canonical canonical_pair qmul)
open GaussianRationalLowerBounds (lower inverse_bound)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal bounded_product_one_left)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedCharacterSquare (squareIndex squareSourceDigit square_index_lookup)
open GeneratedExponentTables (count)
open NonrealEulerCenterPayment (requiredDenominator)
open PrimeWindowNearOneDerivativeBound (derivativeCap inverseRadius near_one_value scheduled_derivative scheduledBuffer)
open PrimeWindowNearOneRawBound (growthRadius)
open PrimeWindowNearOneTaylorBound (valueCap)
open PrimeWindowNearOneVariation (scheduled_distance)
open PrincipalRawPoleSample (lower_weaken)
open QuadraticRightBoxGrid (centeredVertex)
open RationalNormalForm (normalize_well_formed)
open RetainedAxisGridDistance (axisDisplacement withinAxis distance_to_axis)
open RetainedNonrealAxisCenter (lower_of_shift_comparison shiftedClock value)
open RetainedTaylorEvaluationName (clock later_observation sample_at scheduled scheduled_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The square value is bounded by the logarithmic Taylor cap plus
one unit of fractional-log observation error. -/
def squareCap (q : PTm n) := one+valueCap q one

/-- The comparison spends a step of size at most 2/E and one unit
of observation error at scale 1/E. -/
def comparisonCap (q : PTm n) := one+num 16*derivativeCap q

/-- The inverse disk radius pays the exact Euler product and makes
both the positive shift and the comparison lie in the Cauchy chart. -/
def threshold (q : PTm n) :=
  succ (requiredDenominator (num 12*comparisonCap q) (squareCap q*two)+num 4*inverseRadius q)

def stageFloor (q o : PTm n) :=
  let E := threshold q
  clock (shiftedClock q o E+binaryLength (num 3*E))

private def shiftedPoint (J E : PTm n) := centeredVertex J E zero (E+one) zero

private theorem shift_distance (J E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] distanceBounded (shiftedPoint J E) (centeredVertex J one zero one zero) one E := by
  have norm : Γ ⊢[PRAAx] normSq (axisDisplacement E zero (E+one) zero) ≐ one := by
    apply deriveNat
    dsimp only [axisDisplacement]
    rw [normSq_code]
    simp only [ZT.toZ]
    ipra_simps
    ring
  have disk : Γ ⊢[PRAAx] withinAxis E zero (E+one) zero E :=
    le_congr ((congrMul (.eqRefl _) norm).eqTrans (Common.mul_one_right _)).eqSymm
      (.eqRefl _) (le_refl (E*E))
  exact distance_to_axis J E zero (E+one) zero E hE hE disk

private theorem shifted_against_scheduled (t q o J k E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hE : Γ ⊢[PRAAx] le one E) (ht : Γ ⊢[PRAAx] le (binaryLength (num 3*E)) t)
    (hk : Γ ⊢[PRAAx] le (clock t) k) :
    Γ ⊢[PRAAx] distanceBounded (value t q o E) (scheduled q o J k (shiftedPoint J E)) one E := by
  let z := shiftedPoint J E
  let U := scheduled q o J k z
  let V := RetainedTaylorEvaluationName.sample t q o J z
  let W := value t q o E
  let a := E+one
  have left : Γ ⊢[PRAAx] lt E a := le_congr (.eqRefl _) (by dsimp only [a]; ipra_ring) (le_refl _)
  have right : Γ ⊢[PRAAx] le a (num 4*E) := by dsimp only [a]; ipra_le sl hE + 2*sl (zero_le E)
  have further : Γ ⊢[PRAAx] le E (num 32*a) := le_trans (le_of_lt left)
    (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a (Common.one_le_succ (num 31))))
  have can : Γ ⊢[PRAAx] canonical z :=
    canonical_pair _ _ (normalize_well_formed _ _ hE) (normalize_well_formed _ _ hE)
  have chart := RightGridVertexTranslation.centered_vertex_inner_disk J E zero a zero hE further right (zero_le _) (zero_le _)
  have source : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q o J z :=
    .andI (Common.pos_of_one_le hq) (.andI ho (.andI can (RetainedReportVertexAgreement.equivalent_inner_radius J z chart)))
  have raw := RetainedFractionalVertexAgreement.cross_agreement q o J a E zero zero hq ho hE left right (zero_le _) (zero_le _)
  have eRaw : Γ ⊢[PRAAx] ap2 RawCharacterFractionalLogName.nameF t
      (RawCharacterFractionalLogName.data q o a E zero (E*zero) E zero) ≐ W := by
    apply congrAp2 RawCharacterFractionalLogName.nameF (.eqRefl t)
    ipra_congr (RawCharacterFractionalLogName.data (var 0) (var 1) (var 2) (var 3) zero (var 4) (var 3) zero : PTm 5)
      with [.eqRefl q,.eqRefl o,.eqRefl a,.eqRefl E,mul_zero E] using [RawCharacterFractionalLogName.subst_data]
  have across : Γ ⊢[PRAAx] distanceBounded V W two (unit t) :=
    distance_congr (sample_at t q o J z) eRaw (.eqRefl _) (.eqRefl _) (cross_diagonal_at t raw)
  have along := later_observation t k q o J z source hk
  have both := distance_symmetric U W (one+two) (unit t) (unit_positive t)
    (distance_triangle_same U V W one two (unit t) (unit_positive t) along across)
  have pay := le_trans (binary_length_correct (num 3*E)).andE₁ (GaussianExponentialReference.unit_monotone ht)
  exact distance_radius_mono W U (one+two) (unit t) one E (unit_positive t) hE
    (le_congr (by ipra_ring) (one_mul _).eqSymm pay) both

/-- A literal witness for a nonprincipal square yields apartness and
the logarithmic derivative bound on the original shrinking disk. -/
theorem uniform_guard (q o r J k z X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hr : Γ ⊢[PRAAx] lt r q) (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q o r))
    (hz : Γ ⊢[PRAAx] canonical z)
    (hX : Γ ⊢[PRAAx] le (threshold q) X)
    (hNear : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one X)
    (hk : Γ ⊢[PRAAx] le (stageFloor q o) k) :
    let F := scheduled q o J k z
    let D := GaussianRationalHornerDerivative.evaluate (scheduledBuffer q o J k) z
    Γ ⊢[PRAAx] lower F one X ⋏ bounded (qmul D (reciprocal F)) X one := by
  let L := comparisonCap q
  let B := squareCap q
  let E := threshold q
  let H := derivativeCap q
  let R := inverseRadius q
  let t := shiftedClock q o E+binaryLength (num 3*E)
  let j := squareIndex q o
  let a := centeredVertex J one zero one zero
  let w := shiftedPoint J E
  let F := scheduled q o J k z
  let W := scheduled q o J k w
  let D := GaussianRationalHornerDerivative.evaluate (scheduledBuffer q o J k) z
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ _
  have hL : Γ ⊢[PRAAx] le one L := le_add_right _ _
  have hR : Γ ⊢[PRAAx] le one R :=
    GaussianRationalHorner.positive_product _ _ Common.one_le_two (Common.one_le_succ _)
  have hBase : Γ ⊢[PRAAx] le (num 4*R) E := le_trans (le_add_left _ _) (le_succ_self _)
  have rFit : Γ ⊢[PRAAx] le R E :=
    le_trans (by ipra_le 3*sl (zero_le R)) hBase
  have wCan : Γ ⊢[PRAAx] canonical w :=
    canonical_pair _ _ (normalize_well_formed _ _ hE) (normalize_well_formed _ _ hE)
  have wk : Γ ⊢[PRAAx] le (clock zero) k :=
    le_trans (add_le_add_right (num 543) (zero_le t)) hk
  have hj := (square_index_lookup q o r (Common.pos_of_one_le hq) ho hr hw).andE₁
  have wa : Γ ⊢[PRAAx] distanceBounded w a one E := shift_distance J E hE
  have za : Γ ⊢[PRAAx] distanceBounded z a one E := distance_radius_mono_den hE hX hNear
  have wNear : Γ ⊢[PRAAx] distanceBounded w a one R := distance_radius_mono_den hR rFit wa
  have zNear : Γ ⊢[PRAAx] distanceBounded z a one R := distance_radius_mono_den hR rFit za
  have wz : Γ ⊢[PRAAx] distanceBounded z w two E :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same z a w one one E hE za (distance_symmetric _ _ _ _ hE wa))
  have hStep : Γ ⊢[PRAAx] le (two*(R*two)) E := le_congr (by ipra_ring) (.eqRefl _) hBase
  have vDiff := scheduled_distance q o J k w z two E hq ho wk wCan hz wNear hE wz hStep
  have paidObs := shifted_against_scheduled t q o J k E hq ho hE (le_add_left _ _) hk
  have changeZ : Γ ⊢[PRAAx] distanceBounded (value t q o E) F L E :=
    distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [L,comparisonCap,H]; ipra_ring) (.eqRefl _)
      (distance_triangle_same _ W F _ _ _ hE paidObs (distance_symmetric _ _ _ _ hE vDiff))
  have growthFit : Γ ⊢[PRAAx] le (growthRadius q one) R :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (growthRadius q one) Common.one_le_two)
  have cap := near_one_value q j J k w hq hj wk wCan
    (distance_radius_mono_den (Common.one_le_succ _) (le_trans growthFit rFit) wa)
  have obs := shifted_against_scheduled t q j J k E hq hj hE (le_add_left _ _) hk
  have sqCap : Γ ⊢[PRAAx] bounded (value t q j E) B one :=
    norm_from_distance_same (le_refl one) (distance_radius_mono_den (le_refl one) hE obs) cap
  have pay : Γ ⊢[PRAAx] lt (requiredDenominator (num 12*L) (B*two)) E :=
    Order.lt_succ_of_le (le_add_right _ _)
  have apart := lower_of_shift_comparison q o r t E L B F (Common.pos_of_one_le hq) ho hr hw
    (le_add_right _ _) hE (scheduled_canonical q o J k z) sqCap changeZ pay
  have recip := inverse_bound F L E hL hE apart
  have both := bounded_product_one_left hL (scheduled_derivative q o J k z hq ho wk zNear) recip
  have hHL : Γ ⊢[PRAAx] le H L := by dsimp only [L,comparisonCap,H]; ipra_le 1 + 15*sl (zero_le (derivativeCap q))
  have hLarge := le_trans hE hX
  exact .andI (lower_weaken F one X L E hLarge hE
    (le_congr (one_mul E).eqSymm (.eqRefl _) (le_trans hX
      (le_congr (one_mul X) (.eqRefl _) (mul_le_mul_right X hL)))) apart)
    (bounded_radius_mono _ _ _ _ _ hL (le_refl one)
      (le_congr (.eqRefl _) (mul_comm _ _) (le_trans
        (le_congr (Common.mul_one_right (H*E)).eqSymm (.eqRefl _) (mul_le_mul_right E hHL))
        (mul_le_mul_left L hX))) both)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNonrealNewmanGuard
