import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFixedGapCutoffGrowth

/-! A polynomial upper bound for the actual Euler cutoff used to attain
the accuracy of the corrected local chart on the physical fine mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChartCutoffGrowth

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianCoefficientNameBounds (unit)
open GaussianDescentClockArithmetic (power_composition)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open PrimeRemainderFixedGapCutoffGrowth (degree finite_cutoff_le_at_precision)
open PrimeRemainderLocalMeshOperands (meshBase)
open PrimeRemainderUniformFixedGapMesh (precision)
open PrimeRemainderVariableFiniteEulerMesh (finiteCutoff)
open PrimeRemainderVariableFiniteEulerName (columnQuadraticCoefficient uniformPrecisionAtGap_le_dyadic)
open PrimeRemainderVariableFiniteTransform (workingPrecision)
open RetainedEulerFixedGapQuotientBudget (binary_unit_le)
open RetainedMobiusRightStripLower (denominatorLinear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Precision for a dyadic error at most one half of 1/Q^(K+1). -/
def chartStage (q a Q K : PTm n) : PTm n :=
  precision (workingPrecision (succ (binaryLength (pw Q (succ K)))) a) q a Q

/-- The common cutoff at the exact chart accuracy. -/
def chartCutoff (q a Q K : PTm n) : PTm n :=
  finiteCutoff (chartStage q a Q K) (pw a (num 3))

private def precisionCoefficient (q a : PTm n) : PTm n :=
  let A := pw a (num 3)
  let p := binaryLength (succ (count q)*columnQuadraticCoefficient A)
  let B := num 768*A
  (num 8*unit (binaryLength A))*unit p*(B*B)

/-- A coefficient independent of the fine denominator and the chart degree. -/
def cutoffCoefficient (q a : PTm n) : PTm n :=
  let A := pw a (num 3)
  finiteCutoff zero A*pw (precisionCoefficient q a) (degree A)

/-- The power of the fine denominator in the cutoff bound. -/
def cutoffExponent (a K : PTm n) : PTm n :=
  (succ K+two)*degree (pw a (num 3))

private theorem margin_le_linear (a Q : PTm n)
    (h : Γ ⊢[PRAAx] le one (meshBase a Q)) :
    Γ ⊢[PRAAx] le (two*denominatorLinear (meshBase a Q)) (num 192*pw a (num 3)*Q) := by
  let B := meshBase a Q
  have h64 : Γ ⊢[PRAAx] le (num 64) (num 64*B) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 64) h)
  have read : Γ ⊢[PRAAx] num 64+num 128*B ≐ two*denominatorLinear B := by
    unfold denominatorLinear GaussianDyadicPrefixBounds.capLinear
    ipra_ring
  have join : Γ ⊢[PRAAx] num 64*B+num 128*B ≐ num 192*pw a (num 3)*Q := by
    dsimp only [B,meshBase]
    ipra_ring
  exact le_congr read join (add_le_add_right (num 128*B) h64)

private theorem chart_unit_le (q a Q K : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (unit (chartStage q a Q K)) (precisionCoefficient q a*pw Q (succ K+two)) := by
  let A := pw a (num 3)
  let B := two*denominatorLinear (meshBase a Q)
  let V := pw Q (succ K)
  let r := workingPrecision (succ (binaryLength V)) a
  let p := binaryLength (succ (count q)*columnQuadraticCoefficient A)
  let k := binaryLength B
  let W := num 768*A
  let U := unit (binaryLength A)
  let C := precisionCoefficient q a
  have hA := pw_one_le ha (num 3)
  have hBase := positive_product _ _ hA hQ
  have hB := positive_product (Γ := Γ) two (denominatorLinear (meshBase a Q)) Common.one_le_two
    (RetainedFractionalNameInverse.denominator_positive (meshBase a Q))
  have hV := pw_one_le hQ (succ K)
  have hStage : Γ ⊢[PRAAx] le (chartStage q a Q K) (r+(p+(k+k))) :=
    uniformPrecisionAtGap_le_dyadic r q (meshBase a Q) A
  have hDyadic : Γ ⊢[PRAAx] le (unit (chartStage q a Q K)) (unit r*(unit p*(unit k*unit k))) :=
    le_congr (.eqRefl _)
      ((pw_add two r (p+(k+k))).eqTrans
        (congrMul (.eqRefl _) ((pw_add two p (k+k)).eqTrans (congrMul (.eqRefl _) (pw_add two k k)))))
      (unit_monotone hStage)
  have readR : Γ ⊢[PRAAx] unit r ≐ (unit (binaryLength V)*two)*U :=
    (pw_add two (succ (binaryLength V)) (binaryLength A)).eqTrans
      (congrMul (pw_succ two (binaryLength V)) (.eqRefl _))
  have hR : Γ ⊢[PRAAx] le (unit r) (num 8*V*U) :=
    le_congr readR.eqSymm (by ipra_ring)
      (mul_le_mul_right U (mul_le_mul_right two (binary_unit_le V hV)))
  have hK : Γ ⊢[PRAAx] le (unit k) (W*Q) :=
    le_trans (binary_unit_le B hB)
      (le_congr (.eqRefl _) (by dsimp only [W,A]; ipra_ring)
        (mul_le_mul_left (num 4) (margin_le_linear a Q hBase)))
  have combine := le_mul_mono hR (le_mul_mono (le_refl (unit p)) (le_mul_mono hK hK))
  have arrange : Γ ⊢[PRAAx] (num 8*V*U)*(unit p*((W*Q)*(W*Q))) ≐ C*(V*(Q*Q)) := by
    unfold C precisionCoefficient
    dsimp only [p,U,W,A]
    ipra_ring
  have qSquare : Γ ⊢[PRAAx] pw Q two ≐ Q*Q :=
    (pw_succ Q one).eqTrans (congrMul (pw_one Q) (.eqRefl Q))
  have powers : Γ ⊢[PRAAx] V*(Q*Q) ≐ pw Q (succ K+two) :=
    (congrMul (.eqRefl V) qSquare.eqSymm).eqTrans (pw_add Q (succ K) two).eqSymm
  exact le_trans hDyadic (le_congr (.eqRefl _) (arrange.eqTrans (congrMul (.eqRefl _) powers)) combine)

/-- The actual common Euler cutoff for the exact physical chart grows
at most polynomially in the independently chosen fine denominator. -/
theorem chart_cutoff_le_polynomial (q a Q K : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (chartCutoff q a Q K) (cutoffCoefficient q a*pw Q (cutoffExponent a K)) := by
  let A := pw a (num 3)
  let D := degree A
  let s := chartStage q a Q K
  let C := precisionCoefficient q a
  let E := succ K+two
  have hPow := pw_le_pw D (chart_unit_le q a Q K ha hQ)
  have split : Γ ⊢[PRAAx] pw (C*pw Q E) D ≐ pw C D*pw Q (E*D) :=
    (pw_mul_bases C (pw Q E) D).eqTrans (congrMul (.eqRefl _) (power_composition Q E D))
  have bound : Γ ⊢[PRAAx] le (unit (s*D)) (pw C D*pw Q (E*D)) :=
    le_congr (power_composition two s D) split hPow
  exact le_trans (finite_cutoff_le_at_precision s A)
    (le_congr (.eqRefl _) (by unfold cutoffCoefficient cutoffExponent; dsimp only [A,D,C,E]; ipra_ring)
      (mul_le_mul_left (finiteCutoff zero A) bound))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChartCutoffGrowth
