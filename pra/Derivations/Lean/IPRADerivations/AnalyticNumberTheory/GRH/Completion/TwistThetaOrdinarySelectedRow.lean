import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRoundedReport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistAuditTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHEndpointCharacters
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue

/-! The selected report controls the literal twisted root
sum at a guarded rational query and at every funded later split stage. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinarySelectedRow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open FarRightSums (twistedRoots)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (canonical)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open GridCoverNearest (gridAbscissa)
open PrincipalRightGridFormula (denominatorT)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedTaylorDegreeBudget (innerNumerator outerNumerator magnitude)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open TwistAuditTransfer (lipCap stageBudget passRows twisted_sum_of_pass)
open TwistThetaOrdinaryReportSchedule (tableStage)
open TwistThetaOrdinaryRoundedReport (roundedRow rounded_report_vertex halfDenominator denominator_twice)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def resolution (Q J B : PTm n) : PTm n := succ (lipCap Q J*B)

def phaseClock (B : PTm n) : PTm n := binaryLength (stageBudget*B)

def referenceStage (X H B : PTm n) : PTm n := tableStage X H+phasePrecisionFloor (phaseClock B)

def minimumSplitStage (ks B : PTm n) : PTm n := ks+num 550+binaryLength (two*B)

/-- A single reference table can serve the detector and the later
twisted-root transfer. -/
theorem reference_stage_guards (X H B : PTm n) :
    let ks := referenceStage X H B
    Γ ⊢[PRAAx] le (tableStage X H) ks ⋏
      le (phasePrecisionFloor (phaseClock B)) (succ ks) ⋏ le (stageBudget*B) (unit (phaseClock B)) := by
  intro ks
  exact .andI (le_add_right _ _) (.andI (le_trans (le_add_left _ _) (le_succ_self _))
    (binary_length_correct (stageBudget*B)).andE₁)

private theorem split_stage_guards (ks B k : PTm n) (late : Γ ⊢[PRAAx] le (minimumSplitStage ks B) k) :
    Γ ⊢[PRAAx] le ks k ⋏ le (num 550) k ⋏ le (two*B) (unit (succ k)) := by
  let e := binaryLength (two*B)
  have inner : Γ ⊢[PRAAx] le (ks+num 550) k := le_trans (le_add_right _ e) late
  have ex : Γ ⊢[PRAAx] le e (succ k) :=
    le_trans (le_add_left e (ks+num 550)) (le_trans late (le_succ_self k))
  exact .andI (le_trans (le_add_right _ _) inner) (.andI (le_trans (le_add_left _ _) inner)
    (le_trans (binary_length_correct (two*B)).andE₁ (GaussianExponentialReference.unit_monotone ex)))

private theorem derivative_mono (d Q J : PTm n) (below : Γ ⊢[PRAAx] le d Q) :
    Γ ⊢[PRAAx] le (derivativeCap d J) (derivativeCap Q J) := by
  have u := mul_le_mul_left (pw two (num 11)) (Order.succ_le_succ below)
  have v := mul_le_mul_right (pw (succ (anchor J)) two) u
  exact mul_le_mul_right (outerNumerator J) (mul_le_mul_right (outerNumerator J) v)

private theorem resolution_le_mesh (Q L H R : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le R (denominatorT Q L H R) := by
  let M := num 8*(num 262144*Q*pw (H+num 14) two)*(num 16*L)
  have factor : Γ ⊢[PRAAx] le one M := by ipra_pos with [hQ,hL] using [M]
  refine le_congr (Common.mul_one_right R) ?_ (mul_le_mul_left R factor)
  change Γ ⊢[PRAAx] R*M ≐ (num 8*R*(num 262144*Q*pw (H+num 14) two))*(num 16*L)
  unfold M
  ipra_ring

/-- The complete report controls all twisted columns together, provided
the mesh covers the product of the base modulus and the chosen prime. -/
theorem twisted_class_sum_at_rounded_row (q d Q L H J B ks k z : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le (q*d) Q)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (lateness : Γ ⊢[PRAAx] le (minimumSplitStage ks B) k)
    (phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock B)) (succ ks))
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128))
    (hza : Γ ⊢[PRAAx] bounded z (anchor J) one)
    (cut : Γ ⊢[PRAAx] le ((num 8*L+one)*rawDen z+(num 16*L)*realNegative z)
      ((num 16*L)*realPositive J z))
    (right : Γ ⊢[PRAAx] lt (realPositive J z) (two*rawDen z+realNegative z))
    (up : Γ ⊢[PRAAx] le (imagPositive z) (rawDen z*H+imagNegative z))
    (down : Γ ⊢[PRAAx] le (imagNegative z) (rawDen z*H+imagPositive z)) :
    let R := resolution Q J B
    let S := denominatorT Q L H R
    let w := centeredVertex J S H (gridAbscissa J S z) (roundedRow S H z)
    (Γ ⊢[PRAAx] passRows q d J ks w B) →
    (Γ ⊢[PRAAx] bounded (rootSum (twistedRoots q d J k) (length (twistedRoots q d J k)) z)
      (succ (count q)*(two*derivativeCap Q J*B+one)) one) := by
  intro R S w passed
  let M := derivativeCap Q J
  let Dn := halfDenominator Q L H R
  let v := phaseClock B
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have cap := derivative_mono (q*d) Q J hd
  have lip : Γ ⊢[PRAAx] le (lipCap (q*d) J) (lipCap Q J) :=
    add_le_add₂ (mul_le_mul_right (outerNumerator J) cap) cap
  have paid : Γ ⊢[PRAAx] le (lipCap (q*d) J*B) (two*Dn) :=
    le_trans (mul_le_mul_right B lip) (le_trans (le_succ_self _)
      (le_congr (.eqRefl _) (denominator_twice Q L H R) (resolution_le_mesh Q L H R hQ hL)))
  have clock := (binary_length_correct (Γ := Γ) (stageBudget*B)).andE₁
  ipra_rcases split_stage_guards ks B k lateness as ⟨late,h550,small⟩
  ipra_rcases rounded_report_vertex Q L H R J z hQ hL hR hH hc cut right up down as
    ⟨_,_,_,hwc,hw,hDn,near⟩
  exact twisted_sum_of_pass q d J ks k v z w B M Dn
    hq prime odd cop phase late h550 small hc hz hza hwc hw hB hDn near paid clock cap passed

/-- The rounded report coefficient floor bounds the root sum of the
exact twisted table for the chosen prime at the original query. -/
theorem twisted_sum_at_rounded_row (d Q L H J B ks k z : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le d Q)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (lateness : Γ ⊢[PRAAx] le (minimumSplitStage ks B) k)
    (phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock B)) (succ ks))
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128))
    (hza : Γ ⊢[PRAAx] bounded z (anchor J) one)
    (cut : Γ ⊢[PRAAx] le ((num 8*L+one)*rawDen z+(num 16*L)*realNegative z)
      ((num 16*L)*realPositive J z))
    (right : Γ ⊢[PRAAx] lt (realPositive J z) (two*rawDen z+realNegative z))
    (up : Γ ⊢[PRAAx] le (imagPositive z) (rawDen z*H+imagNegative z))
    (down : Γ ⊢[PRAAx] le (imagNegative z) (rawDen z*H+imagPositive z)) :
    let R := resolution Q J B
    let S := denominatorT Q L H R
    let w := centeredVertex J S H (gridAbscissa J S z) (roundedRow S H z)
    (Γ ⊢[PRAAx] passRows one d J ks w B) →
    (Γ ⊢[PRAAx] bounded (rootSum (twistedRoots one d J k) (length (twistedRoots one d J k)) z)
      (two*derivativeCap Q J*B+one) one) := by
  intro R S w passed
  let M := derivativeCap Q J
  have hLevel : Γ ⊢[PRAAx] le (one*d) Q := le_congr (one_mul d).eqSymm (.eqRefl _) hd
  have bound := (twisted_class_sum_at_rounded_row one d Q L H J B ks k z
    prime odd (le_refl one) (PowerResidue.gcd_one_left d) hQ hL hLevel hB hH lateness phase hc hz hza
    cut right up down) passed
  have solo : Γ ⊢[PRAAx] succ (count (one : PTm n))*(two*M*B+one) ≐ two*M*B+one :=
    (congrMul (congrSucc RHEndpointCharacters.count_one) (.eqRefl _)).eqTrans (one_mul _)
  exact bound_congr (.eqRefl _) solo (.eqRefl _) bound

#print axioms reference_stage_guards
#print axioms twisted_class_sum_at_rounded_row
#print axioms twisted_sum_at_rounded_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinarySelectedRow
