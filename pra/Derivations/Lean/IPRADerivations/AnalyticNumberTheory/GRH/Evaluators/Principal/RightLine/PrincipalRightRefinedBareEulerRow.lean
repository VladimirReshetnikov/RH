import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedPrincipalFiniteEulerSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightBareEulerWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRefinedQueries
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Core.LogicTactics

/-! Compare the original right vertex with the bare Euler row on an independently refined real query. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRefinedBareEulerRow

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open ComplexQuarticDyadicTail (dyadic)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength)
open PrincipalRightBareEuler (bareValue mixedBareValue mixedModelValue mixed_model_row_against_bare model_row_against_bare)
open PrincipalRightBareEulerWindow
  (cancellationDenominator cancellationNumerator cancellation_denominator_positive
    subst_cancellationDenominator subst_cancellationNumerator)
open PrincipalRightLiteralEuler (scheduled_corrected_mixed_row_against_euler scheduled_corrected_row_against_euler)
open PrincipalRightLiteralEulerRows (modelValue)
open PrincipalRightLiteralEulerWindow
  (rowNumerator rowDenominator row_denominator_positive subst_rowNumerator subst_rowDenominator)
open PrincipalRightEulerCutoff (rowBudget)
open PrincipalRightLiteralPrefix (sourcePhaseClock sourceWeightClock)
open PrincipalRightUniformDerivative (derivativeCap outerNumerator)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedPrimePowerEulerName (shell)
open RetainedPrincipalFiniteEulerSchedule
  (observation sampleClock mixed_euler_error_scales literal_source_difference_paid)
open RetainedReportEulerStage (principalDifferenceDenominator)
open PrincipalRightRefinedQueries (refined_queries)
open PrincipalRightScheduledQuotient (scheduledPrincipalRow)
open PrincipalRightUnitPrefix (cutoff)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def refinedRowNumerator (q J L T X p Y : PTm n) : PTm n :=
  rowNumerator q J L T X p Y*cancellationDenominator q J L T X+
    cancellationNumerator q J L T X*rowDenominator q J L T X p Y

def refinedRowDenominator (q J L T X p Y : PTm n) : PTm n :=
  rowDenominator q J L T X p Y*cancellationDenominator q J L T X

ipra_subst refinedRowNumerator [subst_rowNumerator,subst_rowDenominator,subst_cancellationNumerator,subst_cancellationDenominator]
ipra_subst refinedRowDenominator [subst_rowDenominator,subst_cancellationDenominator]

theorem refined_row_denominator_positive (q J L T X p Y : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hX : Γ ⊢[PRAAx] le one X) (hY : Γ ⊢[PRAAx] le one Y) :
    Γ ⊢[PRAAx] le one (refinedRowDenominator q J L T X p Y) := by
  ipra_pos with [row_denominator_positive q J L T X p Y hT hX hY,
    cancellation_denominator_positive q J L T X hT hX] using [refinedRowDenominator]

/-- The real step may be refined while the scheduled row is still the
original geometric vertex and the two refined queries use its exact ordinate. -/
theorem scheduled_refined_row_against_bare (q J L S H j m r p Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hm : Γ ⊢[PRAAx] le one m)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hX : Γ ⊢[PRAAx] le (succ r) (cutoff q J L))
    (hB : Γ ⊢[PRAAx] le (binaryLength (succ r)) (S*m))
    (hClock : Γ ⊢[PRAAx] le (sourceWeightClock q J L (S*m)) p)
    (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) (succ r)) :
    let T := S*m
    let X := succ r
    let z := centeredVertex J S H (two*S) j
    Γ ⊢[PRAAx] distanceBounded (scheduledPrincipalRow q J L z)
      (bareValue q T H X p (j*m)) (refinedRowNumerator q J L T X p Y) (refinedRowDenominator q J L T X p Y) := by
  intro T X z
  let j' := j*m
  let z' := centeredVertex J T H (two*T) j'
  let C := source q J (succ (reportSplitStage q J L))
  ipra_rcases refined_queries q J L S H j m hS hm hj as ⟨hT, hj', _, _, same⟩
  have first : Γ ⊢[PRAAx] distanceBounded (scheduledPrincipalRow q J L z') (modelValue q J C T H X p j')
      (rowNumerator q J L T X p Y) (rowDenominator q J L T X p Y) :=
    scheduled_corrected_row_against_euler q J L T H j' r p Y hq hL hT hj' hH hX hB hClock hY hYY
  have second : Γ ⊢[PRAAx] distanceBounded (modelValue q J C T H X p j') (bareValue q T H X p j')
      (cancellationNumerator q J L T X) (cancellationDenominator q J L T X) :=
    model_row_against_bare q J L T H j' X p hq hL hT hj' hH (by ipra_pos) hX hClock
  ipra_metric_chain [same, first, second] with
    [row_denominator_positive q J L T X p Y hT (by ipra_pos) hY,
     cancellation_denominator_positive q J L T X hT (by ipra_pos)]
    using [refinedRowNumerator, refinedRowDenominator]


/-- At the exact original ordinate and report stage, the bare Euler sample uses an
independent real difference denominator in its error bound and evaluation clock. -/
theorem scheduled_mixed_row_against_bare (q J L S H j T r p Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hX : Γ ⊢[PRAAx] le (succ r) (cutoff q J L))
    (hB : Γ ⊢[PRAAx] le (binaryLength (succ r)) T)
    (hClock : Γ ⊢[PRAAx] le (sourceWeightClock q J L T) p)
    (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) (succ r)) :
    let X := succ r
    let z := centeredVertex J S H (two*S) j
    Γ ⊢[PRAAx] distanceBounded (scheduledPrincipalRow q J L z)
      (mixedBareValue q S H X p j T) (refinedRowNumerator q J L T X p Y) (refinedRowDenominator q J L T X p Y) := by
  intro X z
  let C := source q J (succ (reportSplitStage q J L))
  have first : Γ ⊢[PRAAx] distanceBounded (scheduledPrincipalRow q J L z) (mixedModelValue q J C S H X p j T)
      (rowNumerator q J L T X p Y) (rowDenominator q J L T X p Y) :=
    scheduled_corrected_mixed_row_against_euler q J L S H j r p Y T hq hL hS hT hj hH hX hB hClock hY hYY
  have second : Γ ⊢[PRAAx] distanceBounded (mixedModelValue q J C S H X p j T) (mixedBareValue q S H X p j T)
      (cancellationNumerator q J L T X) (cancellationDenominator q J L T X) :=
    mixed_model_row_against_bare q J L S H j X p T hq hL hS hT hj hH (by ipra_pos) hX hClock
  ipra_metric_chain [first, second] with
    [row_denominator_positive q J L T X p Y hT (by ipra_pos) hY,
     cancellation_denominator_positive q J L T X hT (by ipra_pos)]
    using [refinedRowNumerator, refinedRowDenominator]

private theorem power_product {x y a b : PTm n}
    (hx : Γ ⊢[PRAAx] le x (unit a)) (hy : Γ ⊢[PRAAx] le y (unit b)) :
    Γ ⊢[PRAAx] le (x*y) (unit (a+b)) :=
  le_congr (.eqRefl _) (pw_add two a b).eqSymm (Common.mul_le_mul hx hy)

set_option maxHeartbeats 1500000 in
/-- The literal mixed row, including its cancellation correction, costs
at most eleven units of the inverse report majorant. -/
theorem report_refined_row_paid (q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let B := majorantBits q J
    let T := principalDifferenceDenominator q J
    let s := observation q J
    let X := succ (pred (dyadic (shell s)))
    let Y := unit (shell s)
    let p := sampleClock q J L
    Γ ⊢[PRAAx] le (refinedRowNumerator q J L T X p Y*unit B)
      (num 11*refinedRowDenominator q J L T X p Y) := by
  intro B T s X Y p
  let A := anchor J
  let Lx := binaryLength X
  let V := unit B
  let P := unit p
  let U := unit (sourcePhaseClock q J L)
  let D := num 16*resolutionT q L (J+num 8)
  let Q := num 64*X
  let N := num 16*A*V
  let K := succ X*(Lx*num 316)+num 9
  let F := (num 256*Y)*(P*P)
  let eulerDen := (T*P)*F
  let modelDen := (Q*U)*eulerDen
  let err := (num 6*(Lx*Lx)*P+num 174*(T*T)*(X*X))*F+
    ((num 867*Lx)*(P*P)+(X*rowBudget X Lx p p)*(num 256*Y))*(T*P)
  let prefixErr := T*(two*(num 65*U+(X*num 4)*Q)+(X*num 18)*Q)
  let sourceErr := (num 8*(derivativeCap q J*outerNumerator J))*D+num 288*A*(T*T)
  let rd := rowDenominator q J L T X p Y
  let rn := rowNumerator q J L T X p Y
  let cd := cancellationDenominator q J L T X
  let cn := cancellationNumerator q J L T X

  ipra_rcases majorant_caps q J hq as ⟨hB, hA, _⟩
  ipra_rcases mixed_euler_error_scales q J L hq hL as ⟨hU, hUP, hD, hLx, hX, hXs, hQ₀, hY₀⟩
  have hP : Γ ⊢[PRAAx] le (unit (num 120*B)) P := le_trans hU hUP
  have hQ : Γ ⊢[PRAAx] le (unit (num 24*B)) Q :=
    le_trans hQ₀ (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right X (Common.one_le_succ (num 63))))
  have hY : Γ ⊢[PRAAx] le (unit (num 12*B)) (num 256*Y) := by ipra_le! with [hY₀]
  have hT : Γ ⊢[PRAAx] le T (unit (num 10*B)) := le_refl _
  have hV : Γ ⊢[PRAAx] le V (unit B) := le_refl _
  have constant (j : ℕ) (hj : j ≤ 16384) : Γ ⊢[PRAAx] le (num j) (unit B) :=
    le_trans (LeanProofs.IPRA.OrderTactics.num_le_num hj)
      (le_congr (pw_numeral 2 14) (.eqRefl _) (unit_monotone (by ipra_le! with [hB])))
  have into {w a b d : PTm n} (hw : Γ ⊢[PRAAx] le w (unit a))
      (hab : Γ ⊢[PRAAx] le a b) (hbd : Γ ⊢[PRAAx] le (unit b) d) : Γ ⊢[PRAAx] le w d :=
    le_trans hw (le_trans (unit_monotone hab) hbd)

  have a16 := power_product (constant 16 (by decide)) hA
  have weightCap := power_product a16 hV
  have prefix0 : Γ ⊢[PRAAx] le (num 2080*A*V*T) Q :=
    into (power_product (power_product (power_product (constant 2080 (by decide)) hA) hV) hT) (by ipra_le!) hQ
  have prefix1 : Γ ⊢[PRAAx] le (num 416*A*V*T*X) U :=
    into (power_product (power_product (power_product (power_product
      (constant 416 (by decide)) hA) hV) hT) hX) (by ipra_le!) hU
  have prefixPaid : Γ ⊢[PRAAx] le ((num 16*A)*prefixErr*V) (two*(Q*U)) := by
    ipra_le! with [mul_le_mul_right U prefix0, mul_le_mul_right Q prefix1] using [prefixErr]

  have sample0 : Γ ⊢[PRAAx] le (N*num 6*(Lx*Lx)) T :=
    into (power_product (power_product weightCap (constant 6 (by decide))) (power_product hLx hLx)) (by ipra_le!) hT
  have sample1 : Γ ⊢[PRAAx] le (N*num 174*T*(X*X)) P :=
    into (power_product (power_product (power_product weightCap
      (constant 174 (by decide))) hT) (power_product hX hX)) (by ipra_le!) hP
  have sample2 : Γ ⊢[PRAAx] le (N*num 867*Lx) (num 256*Y) :=
    into (power_product (power_product weightCap (constant 867 (by decide))) hLx) (by ipra_le!) hY
  have smallK : Γ ⊢[PRAAx] le (succ X*(Lx*num 316)) (unit (num 30*B)) :=
    into (power_product hXs (power_product hLx (constant 316 (by decide)))) (by ipra_le!) (le_refl _)
  have restK : Γ ⊢[PRAAx] le (num 9) (unit (num 30*B)) :=
    into (constant 9 (by decide)) (by ipra_le!) (le_refl _)
  let e := num 30*B
  have k : Γ ⊢[PRAAx] le K (unit (num 31*B)) :=
    into (le_congr (.eqRefl _) ((pw_succ two e).eqTrans (by unfold unit; ipra_ring)).eqSymm (add_le_add₂ smallK restK))
      (by ipra_le! with [hB] using [e]) (le_refl _)
  have sample3₀ : Γ ⊢[PRAAx] le (N*X*K) P :=
    into (power_product (power_product weightCap hX) k) (by ipra_le!) hP
  have sample3 : Γ ⊢[PRAAx] le (N*X*rowBudget X Lx p p) (P*P) := by
    ipra_le! with [mul_le_mul_right P sample3₀] using [rowBudget, K, P]
  have samplesPaid : Γ ⊢[PRAAx] le (N*err) (num 4*eulerDen) :=
    le_congr (by dsimp only [err]; ipra_ring) (by dsimp only [eulerDen,F]; ipra_ring)
      (add_le_add₂ (add_le_add₂ (mul_le_mul_right (P*F) sample0) (mul_le_mul_right (T*F) sample1))
        (add_le_add₂ (mul_le_mul_right ((P*P)*(T*P)) sample2)
          (mul_le_mul_right ((num 256*Y)*(T*P)) sample3)))
  have sourcePaid : Γ ⊢[PRAAx] le (sourceErr*V) (T*D) := literal_source_difference_paid q J L hq
  have rowPaid : Γ ⊢[PRAAx] le (rn*V) (num 7*rd) :=
    le_congr
      (by
        change Γ ⊢[PRAAx] _ ≐
          (sourceErr*modelDen+(num 16*A)*(prefixErr*eulerDen+err*(Q*U))*(T*D))*V
        dsimp only [N]
        ipra_ring)
      (by
        change Γ ⊢[PRAAx] _ ≐ num 7*((T*D)*modelDen)
        dsimp only [modelDen]
        ipra_ring)
      (add_le_add₂ (mul_le_mul_right modelDen sourcePaid)
        (add_le_add₂ (mul_le_mul_right (eulerDen*(T*D)) prefixPaid)
          (mul_le_mul_right ((Q*U)*(T*D)) samplesPaid)))

  let M := num 34*Lx*V
  let W := D*(Q*U)
  have cancelCap := power_product (power_product (constant 34 (by decide)) hLx) hV
  have cancel0 : Γ ⊢[PRAAx] le (M*(num 16*A)*num 9) D :=
    into (power_product (power_product cancelCap a16) (constant 9 (by decide))) (by ipra_le!) hD
  have cancel1 : Γ ⊢[PRAAx] le (M*(num 16*A)*num 65) Q :=
    into (power_product (power_product cancelCap a16) (constant 65 (by decide))) (by ipra_le!) hQ
  have cancel2 : Γ ⊢[PRAAx] le (M*(num 16*A)*num 22*X) U :=
    into (power_product (power_product (power_product cancelCap a16) (constant 22 (by decide))) hX)
      (by ipra_le!) hU
  have cancel3 : Γ ⊢[PRAAx] le M T := into cancelCap (by ipra_le!) hT
  have cancellation : Γ ⊢[PRAAx] le (cn*V) (num 4*(W*T)) :=
    le_congr
      (by
        change Γ ⊢[PRAAx] _ ≐
          ((num 34*Lx)*(((num 16*A)*(num 9*(Q*U)+(num 65*U+(X*num 4)*Q+(X*num 18)*Q)*D))*T+W))*V
        dsimp only [M]
        ipra_ring)
      (by
        dsimp only [W]
        ipra_ring)
      (add_le_add₂
        (add_le_add₂ (mul_le_mul_right ((Q*U)*T) cancel0) (mul_le_mul_right ((U*D)*T) cancel1))
        (add_le_add₂ (mul_le_mul_right ((Q*D)*T) cancel2) (mul_le_mul_right W cancel3)))
  have cancelPaid : Γ ⊢[PRAAx] le (cn*V) (num 4*cd) :=
    le_trans cancellation (mul_le_mul_left (num 4)
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (W*T) (Common.one_le_succ (num 15)))))
  exact le_congr
    (by
      change Γ ⊢[PRAAx] _ ≐ (rn*cd+cn*rd)*V
      ipra_ring)
    (by
      change Γ ⊢[PRAAx] _ ≐ num 11*(rd*cd)
      ipra_ring)
    (add_le_add₂ (mul_le_mul_right cd rowPaid) (mul_le_mul_right rd cancelPaid))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRefinedBareEulerRow
