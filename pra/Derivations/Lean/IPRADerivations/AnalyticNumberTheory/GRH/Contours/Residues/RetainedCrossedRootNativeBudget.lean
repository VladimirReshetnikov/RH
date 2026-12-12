import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootRounding
import IPRADerivations.Core.OrderTactics

/-! The original constant 323 on the round-paid principal residue, given the numerical harmonic charge. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootNativeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (normSq)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (bounded qnormSq qnormSq_represents bounded_to_cleared comparison_of_cleared bounded_of_cleared comparison_to_cleared)
open OneSidedReportScaleTerms (reportHT reportLT)
open RetainedCrossedRootBin (realCut)
open RetainedCrossedRootReportScale (report_width_squared report_dyadic_guards)
open RetainedCrossedRootRounding (leadingNumeratorAt leadingDenominator paidPrecisionAt principal_residue_paid_width)
open RetainedInteriorRootSquare (strictInterior)
open RetainedLeftBinWeights (weightDenominator weight_denominator_positive)
open RetainedLeftCommonCharge (chargeDenominator chargeBody)
open RetainedLeftWeightedScore (weightedChargeMass)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRectangleResidueSampling (residueFold)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def harmonicBudget (q J h T : PTm n) : Fm PTm n :=
  le (num 352*weightedChargeMass chargeBody J h q) (num 3649*(chargeDenominator*weightDenominator J)*(T*T))

/-- The native radius squared, `323²·y·T⁴`, in the actual rational metric. -/
def nativeRootNorm (z y T : PTm n) : Fm PTm n :=
  RationalArgmin.rationalLE (qnormSq z) (normalize (ZT.ofNat ((num 323*(T*T))*(num 323*(T*T))*y)) one)

/-- Round the native squared root estimate up to an integer radius. -/
theorem rounded_native_root_radius (z y T : PTm n) (h : Γ ⊢[PRAAx] nativeRootNorm z y T) :
    Γ ⊢[PRAAx] bounded z (num 323*(T*T)*succ (isqrt y)) one := by
  let a := rawGaussian z
  let E := rawDen z
  let F := num 323*(T*T)
  let N := (F*F)*y
  let A := F*succ (isqrt y)
  have hE : Γ ⊢[PRAAx] le one E := raw_den_positive z
  have hn := qnormSq_represents z a E hE (raw_represents z)
  have ht := normalize_preserves_value (ZT.ofNat N) one (le_refl (Γ := Γ) one)
  have hc := comparison_to_cleared _ _ _ _ _ _ hn ht h
  have hy : Γ ⊢[PRAAx] le y (succ (isqrt y)*succ (isqrt y)) := by ipra_le! with [lt_isqrt_succ_sq (Γ := Γ) y]
  have ha : Γ ⊢[PRAAx] le N (A*A) :=
    le_congr (.eqRefl _) (by dsimp only [A]; ipra_ring) (mul_le_mul_left (F*F) hy)
  exact bounded_of_cleared z a E A one hE (le_refl one) (raw_represents z)
    (le_congr (by ipra_ring) (.eqRefl _) (le_trans hc (mul_le_mul_right (E*E) ha)))

private theorem radius_paid (r q J h T : PTm n) (hh : Γ ⊢[PRAAx] le (num 10) h) (hT : Γ ⊢[PRAAx] le one T)
    (hc : Γ ⊢[PRAAx] harmonicBudget q J h T) :
    let G := unit r
    let A := leadingNumeratorAt (num 8) q J h h
    let D := leadingDenominator J
    Γ ⊢[PRAAx] le (A*G+D) ((num 291*h*(T*T))*(D*G)) := by
  intro G A D
  let V := h*(T*T)
  have hV : Γ ⊢[PRAAx] le (num 10) V := by
    dsimp only [V]
    ipra_le! with [Common.mul_le_mul hh (by ipra_pos : Γ ⊢[PRAAx] le one (T*T))]
  have whole : Γ ⊢[PRAAx] le (A+D) ((num 291*V)*D) := by
    have h1 := mul_le_mul_left (num 56*h) hc
    have h2 := mul_le_mul_left D hV
    dsimp only [A, D, V, leadingNumeratorAt, leadingDenominator, chargeDenominator, harmonicBudget] at h1 h2 ⊢
    ipra_le! with [h1, h2]
  have atG : Γ ⊢[PRAAx] le (A*G+D) ((A+D)*G) := by
    ipra_le! with [mul_le_mul_left D (by ipra_pos : Γ ⊢[PRAAx] le one G)]
  refine le_trans atG ?_
  dsimp only [V] at whole
  ipra_le! with [mul_le_mul_right G whole]

private theorem square_paid (z y h T : PTm n)
    (hwidth : Γ ⊢[PRAAx] le (num 100*(h*h)) (num 121*y))
    (hz : Γ ⊢[PRAAx] bounded z (num 291*h*(T*T)) one) : Γ ⊢[PRAAx] nativeRootNorm z y T := by
  let P := num 291*h*(T*T)
  let Y := (num 323*(T*T))*(num 323*(T*T))*y
  let d := rawDen z
  let a := rawGaussian z
  let E := d*d
  have hd : Γ ⊢[PRAAx] le one d := raw_den_positive z
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos
  have raw : Γ ⊢[PRAAx] le (normSq a) ((P*P)*E) :=
    le_congr (by ipra_ring) (.eqRefl _) (bounded_to_cleared z a d P one hd (le_refl one) (raw_represents z) hz)
  have root : Γ ⊢[PRAAx] le (P*P) Y := by
    have h1 := mul_le_mul_left ((T*T)*(T*T)) hwidth
    dsimp only [P, Y]
    ipra_le! with [h1]
  exact comparison_of_cleared _ _ _ _ E one hE (le_refl one) (qnormSq_represents z a d hd (raw_represents z))
    (normalize_preserves_value (ZT.ofNat Y) one (le_refl one))
    (by ipra_le! with [raw, mul_le_mul_right E root])

/-- The common harmonic and rounded-width budgets pay the native
constant for any literal rational residue sum. -/
theorem native_norm_of_rounded_width (z r y q J T : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hT : Γ ⊢[PRAAx] le one T) :
    let h := reportHT y
    (Γ ⊢[PRAAx] harmonicBudget q J h T) →
    (Γ ⊢[PRAAx] bounded z
      (leadingNumeratorAt (num 8) q J h h*unit r+leadingDenominator J) (leadingDenominator J*unit r)) →
    (Γ ⊢[PRAAx] nativeRootNorm z y T) := by
  intro h hc mark
  have width := report_width_squared y hy
  have den : Γ ⊢[PRAAx] le one (leadingDenominator J*unit r) := by
    ipra_pos with [weight_denominator_positive (Γ := Γ) J] using [leadingDenominator]
  exact square_paid _ y h T width.andE₂ (bounded_radius_mono _ _ _ _ _ den (le_refl one)
    (by ipra_le! with [radius_paid r q J h T width.andE₁ hT hc]) mark)

/-- The exact native constant `323` is an object bound on the literal principal residue, once the original harmonic sum is paid. -/
theorem principal_residue_native_constant (p r n₀ y q J L S X U : PTm n)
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
    (Γ ⊢[PRAAx] harmonicBudget q J h T) →
    (Γ ⊢[PRAAx] nativeRootNorm (residueFold p y h J S X U R) y T) := by
  intro h T R s i z hit strict cut hp hc
  have clock := report_dyadic_guards n₀ y hy hyn
  have mark := principal_residue_paid_width p r n₀ y q J L S X U hy hyn hq hL hS hX hU strict cut hp
  exact native_norm_of_rounded_width (residueFold p y h J S X U R) r y q J T hy clock.andE₁ hc mark

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootNativeBudget
