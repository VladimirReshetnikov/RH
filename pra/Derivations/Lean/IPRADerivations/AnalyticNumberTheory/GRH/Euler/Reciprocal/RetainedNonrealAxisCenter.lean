import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedEulerCenterReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerCorrectionCap
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalFactorialNamedClock
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawPoleSample

/-! A computed positive bound for the original retained Taylor value
at one when its generated square has a nonprincipal witness. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonrealAxisCenter

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GeneratedExponentTables (count)
open GeneratedCharacterSquare (squareIndex squareSourceDigit square_index_lookup)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalHorner (qmul canonical canonical_congr)
open GaussianRationalReciprocal (reciprocal qone bound_congr)
open GaussianRationalLowerBounds (lower inverse_bound reciprocal_identity_of_lower)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianEulerCorrection (correction)
open FactorialLevelEulerProduct (modulus)
open CofinalFactorialEulerProduct (commonFloor height strict_product_near_one)
open NonrealEulerCenterPayment (eulerCombination requiredDenominator cube_scale_pays)
open NonrealEulerCorrectionCap (commonWeightClock rowStage row_stage_pays correction_cap)
open NonrealEulerApproximateCenterPayment (shiftDenominator approximate_inverse_lower center_lower_with_slack)
open RawCharacterFractionalLogName (nameF data tailIndex)
open RawCharacterFractionalLogTail (stage)
open RetainedEulerCenterReadback (center lipschitz squareCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shift (q J J' : PTm n) : PTm n :=
  shiftDenominator (num 12) (lipschitz q J) (squareCap q J')

def cutoff (E : PTm n) : PTm n :=
  stage (tailIndex (num 14) zero E) zero E + PrincipalFactorialEulerProduct.minimum E

def branchClock (q M o E : PTm n) : PTm n :=
  commonFloor (num 14) M q o (E+one) E zero zero E (height zero zero) one

/-- One clock for both original fractional-log values to participate in
the same finite Euler product at the strict-right shift 1/E. -/
def shiftedClock (q o E : PTm n) : PTm n :=
  let M := cutoff E
  binaryLength (two*E)+(branchClock q M o E+branchClock q M (squareIndex q o) E)

def centerClock (q o J J' : PTm n) : PTm n :=
  let E := shift q J J'
  let M := cutoff E
  binaryLength (two*E)+(branchClock q M o E+branchClock q M (squareIndex q o) E)

private def factorClock (q M E t : PTm n) : PTm n :=
  let s := rowStage q (fact M)
  t+(s+s+num 14)+PrincipalFactorialNamedClock.clockFloor q M E E

/-- The original strict-right fractional-log sample at physical 1+1/E. -/
def value (t q o E : PTm n) : PTm n :=
  ap2 nameF t (data q o (E+one) E zero zero E zero)

private def inverse (p M q o E : PTm n) : PTm n :=
  correction (modulus q M) (ChangedLevelNamedFactorTable.table p q (fact M) o (E+one) E zero zero E)

private theorem inverse_read (p M q o E : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    let m := quo (modulus q M) q
    Γ ⊢[PRAAx] correction (q*m) (ChangedLevelNamedFactorTable.table p q m o (E+one) E zero zero E) ≐
      inverse p M q o E := by
  have e : Γ ⊢[PRAAx] quo (modulus q M) q ≐ fact M := Division.quo_eq_mul hq (.eqRefl _)
  change Γ ⊢[PRAAx] correction (q*quo (modulus q M) q)
    (ChangedLevelNamedFactorTable.table p q (quo (modulus q M) q) o (E+one) E zero zero E) ≐
    correction (q*fact M) (ChangedLevelNamedFactorTable.table p q (fact M) o (E+one) E zero zero E)
  ipra_congr
    (correction (var 0) (ChangedLevelNamedFactorTable.table (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6) zero zero (var 6)) : PTm 7)
    with [congrMul (.eqRefl q) e,.eqRefl p,.eqRefl q,e,.eqRefl o,.eqRefl (E+one),.eqRefl E]
    using [GaussianEulerCorrection.subst_correction,ChangedLevelNamedFactorTable.subst_table,
      ConciseIPRA.PTm.subst_zero]

private theorem axis_value_congr (t q o E : PTm n) {a b u v d : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ E+one) (hb : Γ ⊢[PRAAx] b ≐ E)
    (hu : Γ ⊢[PRAAx] u ≐ zero) (hv : Γ ⊢[PRAAx] v ≐ zero) (hd : Γ ⊢[PRAAx] d ≐ E) :
    Γ ⊢[PRAAx] ap2 nameF t (data q o a b u v d zero) ≐ value t q o E := by
  unfold value
  ipra_congr (ap2 nameF (var 0) (data (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) zero) : PTm 8)
    with [.eqRefl t,.eqRefl q,.eqRefl o,ha,hb,hu,hv,hd]
    using [RawCharacterFractionalLogName.subst_data,ConciseIPRA.PTm.subst_zero]

private theorem branch (p M t q o E : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q)) (hE : Γ ⊢[PRAAx] le one E)
    (hM : Γ ⊢[PRAAx] le (stage (tailIndex (num 14) zero E) zero E) M)
    (ht : Γ ⊢[PRAAx] le (branchClock q M o E) t) (hp : Γ ⊢[PRAAx] le t p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (value t q o E) (inverse p M q o E)) qone (num 7) (unit (num 14)) := by
  have strict : Γ ⊢[PRAAx] lt E (E+one) := le_congr (.eqRefl _) (by ipra_ring) (le_refl (succ E))
  have src : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o (E+one) E E :=
    .andI (Common.one_le_of_pos hq) (.andI ho (.andI hE (.andI strict hE)))
  exact distance_congr (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (inverse_read p M q o E hq))
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (strict_product_near_one (num 14) M t p q o (E+one) E zero zero E src hM ht hp)

/-- Pay the exact three-four-one comparison for an arbitrary target
near the positive rational shift. The denominator may be chosen from
any proved square-value and distance bounds. -/
theorem lower_of_shift_comparison (q o r t E L B z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hr : Γ ⊢[PRAAx] lt r q) (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q o r))
    (ht : Γ ⊢[PRAAx] le (shiftedClock q o E) t)
    (hE : Γ ⊢[PRAAx] le one E)
    (hCenter : Γ ⊢[PRAAx] canonical z)
    (hSquare : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (value t q (squareIndex q o) E) B one)
    (hNear : Γ ⊢[PRAAx] distanceBounded (value t q o E) z L E)
    (hPay : Γ ⊢[PRAAx] lt (requiredDenominator (num 12*L) (B*two)) E) :
    Γ ⊢[PRAAx] lower z L E := by
  let M := cutoff E
  let p := factorClock q M E t
  let s := rowStage q (fact M)
  let j := squareIndex q o
  let K := commonWeightClock p E
  let A := PrincipalPrimeFactorTable.table q (fact M) K (PrincipalFactorialEulerProduct.phaseFloor M E)
    (E+one) E zero zero E
  let u := correction (modulus q M) A
  let P := reciprocal u
  let F := value t q o E
  let G := value t q j E
  let U := inverse p M q o E
  let V := inverse p M q j E
  have hq1 := Common.one_le_of_pos hq
  have hj := (square_index_lookup q o r hq ho hr hw).andE₁
  have hM : Γ ⊢[PRAAx] le (stage (tailIndex (num 14) zero E) zero E) M := le_add_right _ _
  have ht1 : Γ ⊢[PRAAx] le (branchClock q M o E) t :=
    le_trans (le_add_right _ _) (le_trans (le_add_left _ _) ht)
  have ht2 : Γ ⊢[PRAAx] le (branchClock q M j E) t :=
    le_trans (le_add_left _ _) (le_trans (le_add_left _ _) ht)
  have hp : Γ ⊢[PRAAx] le t p := le_trans (le_add_right _ _) (le_add_right _ _)
  have hp1 : Γ ⊢[PRAAx] le (s+s+num 14) p := le_trans (le_add_left _ _) (le_add_right _ _)
  have hp2 : Γ ⊢[PRAAx] le (PrincipalFactorialNamedClock.clockFloor q M E E) p := le_add_left _ _
  have principal := PrincipalFactorialNamedClock.named_lower q M p E E hq1 hE hE (le_add_left _ _) hp2
  have h24 : Γ ⊢[PRAAx] le one (num 24*E) := GaussianRationalHorner.positive_product _ _
    (Common.one_le_succ (num 23)) hE
  have Pcap : Γ ⊢[PRAAx] GaussianRationalMetric.bounded P (two*(num 12*E)) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (inverse_bound u one (num 24*E) (le_refl one) h24 principal.andE₂)
  have Punit : Γ ⊢[PRAAx] qmul P u ≐ qone :=
    (qmul_commutative P u).eqTrans (reciprocal_identity_of_lower u one (num 24*E) (le_refl one) h24 principal.andE₂)
  have Pnear : Γ ⊢[PRAAx] distanceBounded (qmul P u) qone (num 7) (unit (num 14)) :=
    distance_radius_mono_same (unit_positive _) (zero_le _)
      (distance_congr Punit.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (distance_refl_zero qone (unit (num 14)) (unit_positive _)))
  have Unear := branch p M t q o E hq ho hE hM ht1 hp
  have Vnear := branch p M t q j E hq hj hE hM ht2 hp
  have joint := NonrealEulerProductTransport.product_near_one_dyadic P F G u U V (num 14)
    (le_refl _) Pnear Unear Vnear
  have disk := correction_cap q (fact M) o r p A (E+one) E E s hq ho hr hw hE hp1 principal.andE₁
    (row_stage_pays q (fact M))
  have hF : Γ ⊢[PRAAx] canonical F := canonical_congr
    (RawCharacterFractionalLogName.sample_at t q o (E+one) E zero zero E zero)
    (GaussianRationalFiniteSum.sum_canonical _ _ _)
  exact center_lower_with_slack P F G z E (num 12) L B two hE (Common.one_le_succ (num 11))
    (Common.one_le_succ one) hCenter hF Pcap hSquare hNear
    (approximate_inverse_lower _ _ disk joint) hPay

/-- Every sufficiently late actual centered Taylor sample at one has
the stated positive norm bound. The only character classification
input is a literal witness for its generated nonprincipal square. -/
theorem center_lower (q o r J J' t : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hr : Γ ⊢[PRAAx] lt r q) (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q o r))
    (ht : Γ ⊢[PRAAx] le (centerClock q o J J') t) :
    Γ ⊢[PRAAx] lower (center t q o J one zero zero) (lipschitz q J) (shift q J J') := by
  let E := shift q J J'
  let j := squareIndex q o
  let L := lipschitz q J
  let B := squareCap q J'
  have hE : Γ ⊢[PRAAx] le one E := pw_one_le (Common.one_le_succ _) _
  have hq1 := Common.one_le_of_pos hq
  have hj := (square_index_lookup q o r hq ho hr hw).andE₁
  have ht0 : Γ ⊢[PRAAx] le (binaryLength (two*E)) t := le_trans (le_add_right _ _) ht
  have hi : Γ ⊢[PRAAx] lt E (E+one) := le_congr (.eqRefl _) (by ipra_ring) (le_refl (succ E))
  have wide : Γ ⊢[PRAAx] le (E+one) (num 4*E) := by ipra_le sl hE + 2*sl (zero_le E)
  have hSquare : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (value t q j E) B one :=
    bound_congr (axis_value_congr t q j E (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_zero E) (.eqRefl _))
      (.eqRefl _) (.eqRefl _)
      (RetainedNearOneVertex.fractional_bound t q j J' E zero (E+one) zero hq1 hj hE hi wide (zero_le _) (zero_le _))
  have late : Γ ⊢[PRAAx] le (two*E) (unit t) :=
    le_trans (binary_length_correct (two*E)).andE₁ (GaussianExponentialReference.unit_monotone ht0)
  have change := RetainedNearOneVertex.shifted_to_center t q o J one zero zero E hq1 ho (le_refl one)
    hE (zero_le _) (zero_le _) late
  have hNear : Γ ⊢[PRAAx] distanceBounded (value t q o E) (center t q o J one zero zero) L E :=
    distance_congr (axis_value_congr t q o E (congrAdd (one_mul E) (.eqRefl _)) (one_mul E)
      (zero_mul E) (mul_zero _) (one_mul E)) (.eqRefl _) (.eqRefl _) (.eqRefl _) change
  have hCenter : Γ ⊢[PRAAx] canonical (center t q o J one zero zero) := canonical_congr
    (RetainedTaylorEvaluationName.sample_at t q o J _) (GaussianRationalHorner.horner_canonical _ _ _)
  exact lower_of_shift_comparison q o r t E L B _ hq ho hr hw ht hE hCenter hSquare hNear
    (cube_scale_pays (num 12*L) (B*two))

/-- An explicit reciprocal-name index for the original centered
Taylor evaluation. -/
def apartClock (q o J J' : PTm n) : PTm n := centerClock q o J J'+binaryLength (shift q J J')

/-- The bound at one supplies the original reciprocal-name interface. -/
theorem center_apart (q o r J J' : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hr : Γ ⊢[PRAAx] lt r q) (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q o r)) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.apart RetainedTaylorEvaluationName.nameF (apartClock q o J J')
      (RetainedTaylorEvaluationName.data q o J (QuadraticRightBoxGrid.centeredVertex J one zero one zero)) := by
  let h := apartClock q o J J'
  let E := shift q J J'
  let L := lipschitz q J
  let t := GaussianNameReciprocal.anchor h
  let z := center t q o J one zero zero
  have ht : Γ ⊢[PRAAx] le (centerClock q o J J') t := le_trans (le_add_right _ _) (le_add_right _ _)
  have hE : Γ ⊢[PRAAx] le one E := pw_one_le (Common.one_le_succ _) _
  have hL : Γ ⊢[PRAAx] le one L := le_add_right _ _
  have margin := center_lower q o r J J' t hq ho hr hw ht
  have den : Γ ⊢[PRAAx] le E (unit (apartClock q o J J')) :=
    le_trans (binary_length_correct E).andE₁ (GaussianExponentialReference.unit_monotone (le_add_left _ _))
  exact PrincipalRawPoleSample.lower_weaken z one (unit (apartClock q o J J')) L E
    (unit_positive _) hE
    (le_congr (one_mul E).eqSymm (.eqRefl _)
      (le_trans den (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hL)))) margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonrealAxisCenter
