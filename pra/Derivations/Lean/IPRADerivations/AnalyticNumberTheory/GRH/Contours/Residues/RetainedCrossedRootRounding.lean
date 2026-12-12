import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootReportScale

/-! Pay the two finite sample losses on the original principal residue sum at a later observation. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootRounding

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianRationalMetric (bounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open OneSidedReportScaleTerms (reportHT reportLT)
open RetainedCrossedRootBin (realCut)
open RetainedCrossedRootReportScale (principal_payoff_at_report_scales principal_payoff_at_report_width report_smoothing_guards)
open RetainedCrossedRootWeightCap (lowDenominator weightedScale weightedScaleAt roundingNumerator commonRounding commonDenominator
  common_denominator_positive)
open RetainedInteriorRootSquare (strictInterior)
open RetainedLeftBinWeights (weightDenominator weight_denominator_positive)
open RetainedLeftCommonCharge (chargeDenominator chargeBody)
open RetainedLeftWeightedScore (weightedChargeMass)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRectangleResidueSampling (residueFold)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leadingNumeratorAt (K q J h B : PTm n) : PTm n := (num 7*K)*B*weightedChargeMass chargeBody J h q

def leadingNumerator (q J h B : PTm n) : PTm n := num 63*B*weightedChargeMass chargeBody J h q

def leadingDenominator (J : PTm n) : PTm n := num 32*weightDenominator J

private def radialCost (y h B R : PTm n) : PTm n :=
  length R*(num 384*pw (y+h) (num 3)+num 144*B*h*y)

def roundingCostAt (K q J y h B R : PTm n) : PTm n := two*leadingNumeratorAt K q J h B+radialCost y h B R

def roundingCost (q J y h B R : PTm n) : PTm n := two*leadingNumerator q J h B+radialCost y h B R

def paidPrecisionAt (K r q J y h B R : PTm n) : PTm n := r+binaryLength (roundingCostAt K q J y h B R)

/-- The root-sampler precision can be chosen after the marked geometry and the original root table. -/
def paidPrecision (r q J y h B R : PTm n) : PTm n := r+binaryLength (roundingCost q J y h B R)

private theorem precision_pays (k p r q J y h B R : PTm n)
    (hp : Γ ⊢[PRAAx] le (paidPrecisionAt k r q J y h B R) p) :
    Γ ⊢[PRAAx] le (roundingCostAt k q J y h B R*unit r) (unit p) := by
  let K := roundingCostAt k q J y h B R
  have c : Γ ⊢[PRAAx] le K (unit (binaryLength K)) := (binary_length_correct K).andE₁
  have expand : Γ ⊢[PRAAx] unit (binaryLength K)*unit r ≐ unit (paidPrecisionAt k r q J y h B R) :=
    (mul_comm _ _).eqTrans (pw_add two r (binaryLength K)).eqSymm
  exact le_trans (le_congr (.eqRefl _) expand (mul_le_mul_right (unit r) c))
    (pw_le_pw_exp (Common.one_le_succ one) hp)

/-- All literal rounding, including the norm excess of the sampled phase,
can be paid by a single absolute dyadic allowance on the original fold. -/
theorem residue_fold_dyadic_rounding_at_amplitude (k p r y h q J S X U B R : PTm n)
    (hh : Γ ⊢[PRAAx] le one h)
    (hp : Γ ⊢[PRAAx] le (paidPrecisionAt k r q J y h B R) p)
    (original : Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R)
      ((num 28*weightedScaleAt k p h B)*weightedChargeMass chargeBody J h q+chargeDenominator*(length R*commonRounding p y h J B))
      (chargeDenominator*commonDenominator p h J)) :
    Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R)
      (leadingNumeratorAt k q J h B*unit r+leadingDenominator J) (leadingDenominator J*unit r) := by
  let A := leadingNumeratorAt k q J h B
  let D := leadingDenominator J
  let V := unit p
  let G := unit r
  let C := radialCost y h B R
  let K := roundingCostAt k q J y h B R
  let W := weightDenominator J
  let F := lowDenominator p h
  let T := chargeDenominator*commonDenominator p h J
  let E := roundingNumerator p y h B
  let P := (num 28*weightedScaleAt k p h B)*weightedChargeMass chargeBody J h q
  let Q := chargeDenominator*(length R*commonRounding p y h J B)
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos using [V, unit]
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [weight_denominator_positive (Γ := Γ) J] using [D, leadingDenominator]
  have hT : Γ ⊢[PRAAx] le one T := by
    ipra_pos with [common_denominator_positive (Γ := Γ) p h J hh] using [T, chargeDenominator]
  have paid : Γ ⊢[PRAAx] le (length R*E*V) (C*F) := by
    ipra_le! with [hV, hh] using [E, roundingNumerator, C, radialCost, F, lowDenominator, V]
  have phase : Γ ⊢[PRAAx] le (P*(D*V)) ((A*V+(two*A)*D)*T) := by
    ipra_le! with [hD] using [P, T, D, A, leadingDenominator, leadingNumeratorAt, weightedScaleAt,
      commonDenominator, chargeDenominator, V]
  have round : Γ ⊢[PRAAx] le (Q*(D*V)) ((C*D)*T) := by
    ipra_le! with [paid] using [Q, T, commonRounding, commonDenominator, chargeDenominator, V, E, F, W]
  have mid : Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R) (A*V+K*D) (D*V) :=
    bounded_radius_mono _ (P+Q) T _ _ hT (by ipra_pos with [hD, hV])
      (by ipra_le! with [phase, round] using [K, roundingCostAt, A, C]) original
  exact bounded_radius_mono _ _ (D*V) _ (D*G) (by ipra_pos with [hD, hV]) (by ipra_pos with [hD] using [G, unit])
    (by ipra_le! with [precision_pays k p r q J y h B R hp]) mid

theorem residue_fold_dyadic_rounding (p r y h q J S X U B R : PTm n)
    (hh : Γ ⊢[PRAAx] le one h)
    (hp : Γ ⊢[PRAAx] le (paidPrecision r q J y h B R) p)
    (original : Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R)
      ((num 28*weightedScale p h B)*weightedChargeMass chargeBody J h q+chargeDenominator*(length R*commonRounding p y h J B))
      (chargeDenominator*commonDenominator p h J)) :
    Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R)
      (leadingNumerator q J h B*unit r+leadingDenominator J) (leadingDenominator J*unit r) := by
  have eq : Γ ⊢[PRAAx] leadingNumeratorAt (num 9) q J h B ≐ leadingNumerator q J h B := by
    unfold leadingNumeratorAt leadingNumerator
    ipra_ring
  have cost : Γ ⊢[PRAAx] roundingCostAt (num 9) q J y h B R ≐ roundingCost q J y h B R :=
    congrAdd (congrMul (.eqRefl _) eq) (.eqRefl _)
  have b : Γ ⊢[PRAAx] binaryLength (roundingCostAt (num 9) q J y h B R) ≐ binaryLength (roundingCost q J y h B R) := by
    ipra_congr (binaryLength (var 0) : PTm 1) with [cost] using [GaussianRootSchedule.subst_binaryLength]
  have clock : Γ ⊢[PRAAx] paidPrecisionAt (num 9) r q J y h B R ≐ paidPrecision r q J y h B R :=
    congrAdd (.eqRefl _) b
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (congrAdd (congrMul eq (.eqRefl _)) (.eqRefl _)) (.eqRefl _)
    (residue_fold_dyadic_rounding_at_amplitude (num 9) p r y h q J S X U B R hh
      (le_congr clock.eqSymm (.eqRefl _) hp) original)

/-- Evaluate the same original principal root term at a paid clock, retaining only the leading charge and an absolute dyadic error. -/
theorem principal_residue_paid_rounding (p r n₀ y q J L S X U : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X)) (hU : Γ ⊢[PRAAx] le U (S*succ J)) :
    let h := reportHT y
    let T := reportLT n₀
    let B := reportHT (y+h)
    let R := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let z := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) z ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) z))) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) z))) →
    (Γ ⊢[PRAAx] le (paidPrecision r q J y h B R) p) →
    (Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R)
      (leadingNumerator q J h B*unit r+leadingDenominator J) (leadingDenominator J*unit r)) := by
  intro h T B R s i z hit strict cut hp
  exact residue_fold_dyadic_rounding p r y h q J S X U B R (report_smoothing_guards y hy).andE₁ hp
    (principal_payoff_at_report_scales p n₀ y q J L S X U hy hyn hq hL hS hX hU strict cut)

theorem principal_residue_paid_width (p r n₀ y q J L S X U : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X)) (hU : Γ ⊢[PRAAx] le U (S*succ J)) :
    let h := reportHT y
    let T := reportLT n₀
    let R := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let z := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) z ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) z))) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) z))) →
    (Γ ⊢[PRAAx] le (paidPrecisionAt (num 8) r q J y h h R) p) →
    (Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R)
      (leadingNumeratorAt (num 8) q J h h*unit r+leadingDenominator J) (leadingDenominator J*unit r)) := by
  intro h T R s i z hit strict cut hp
  exact residue_fold_dyadic_rounding_at_amplitude (num 8) p r y h q J S X U h R (report_smoothing_guards y hy).andE₁ hp
    (principal_payoff_at_report_width p n₀ y q J L S X U hy hyn hq hL hS hX hU strict cut)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootRounding
