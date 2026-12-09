import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeCentresClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeSourceDensity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsBlockSubstStages
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartProgramReadback

/-!
# The free field `externalCutoff` raises the centre stage of every configuration

Notation of `PrimeRemainderPairedSourceConfiguration`: a configuration `s` (an `Inputs`) stores its
centre at the stage

    centerStage s q = centerClock q J a Q K,    J = length, a = scale, K = order,
    Q = fineDenominator s = pairFineDenominator q m d J a K ext extra,

where `ext = externalCutoff(s)` is a free field: it enters only the cutoff demand
`X = ext + chartCutoff(q) + chartCutoff(m)` of the shared scan. By `pair_fine_clock` the fine
denominator pays the physical step floor of its own scan: `fineFloor(a, T) ≤ Q` with
`T = sharedRatio(…, X) + 1 = 2·(… + bl(chargeTarget + X)) + 1`. Hence `Q ≥ T ≥ bl(X) ≥ bl(ext)`.

None of the `*Min` fields (`coarseMin`, `logMin`, `rootMin`, `harmonicMin`) enters the centre stage
(it reads only `q, J, a, Q, K`); `externalCutoff` does, through `Q`. The scale `a` also grows with
the node (for the moving configuration `a = 2^{⌊blog k/e⌋}`), but that gives only a node-dependent
precision; the free field gives a precision `r(x)` that is a program of the datum, uniform over all
nodes.

## Results (arbitrary terms, arbitrary context)

* `fine_denominator_above`: `1 ≤ Q` and `bl(ext) ≤ Q` for `Q = pairFineDenominator q m d J a K ext
  extra`, whenever `1 ≤ a`;
* `config_centre_stage`: for every configuration `s`, every modulus program `q` and input `y` with
  `1 ≤ a(y)`: if `2^{2^r} ≤ ext(y)` then `centerClock r q(y) J(y) ≤ centerStage s q (y)`
  (`2^r ≤ bl(ext) ≤ Q ≤ a³·Q^{K+1}`, then `NodeCentresClock.centre_stage_paid`);
* `node_centre_stage`: **every node**: for the moving configuration `movingConfig (liftInputs s₀) t`
  read at a packed input `(k, x)` (in particular at every node `X_i = (k_i, x)`), if
  `2^{2^r} ≤ externalCutoff(s₀)(x)` then the centre stage is at least
  `centerClock r q(x) J(x)` with `q = leftModulus(s₀)`, `J = length(s₀)` read at the datum. The
  precision `r` is any program of the datum: raising the free field `externalCutoff(s₀)` to
  `2^{2^{r(x)}}` pays it at every node at once.

Not proved here: nothing beyond the displayed hypotheses. The hypothesis `2^{2^r} ≤ ext(x)` is a
choice of the free field, not an open input.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCentresStage

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open GaussianRootScheduleOrder (binary_length_mono)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderCenterClock (subst_comparison_clock)
open PrimeRemainderChartProgramReadback (subst_chosenCenterClock)
open PrimeRemainderPairFineClock (pairFineDenominator pair_fine_clock)
open PrimeRemainderPairScale (pairFineExtra)
open PrimeRemainderPairedSourceConfiguration (Inputs centerStage fineDenominator orderedGrid)
open PrimeRemainderSharedScanSchedule (sharedRatio sharedTarget)
open PrimeRemainderWindowIntegerSmoothing (at_cutoff_field)
open RetainedReportRadiusBudget (binary_length_ge_of_unit)
open SignedGammaWindowSelection.Grid (scalarAt)
open NearRowsCofinal (movingConfig)
open NearRowsBlockGrid (liftInputs)
open NearRowsBlockSubstStages (subst_pairFineDenominator)
open NodeCentresClock (centre_stage_paid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst PrimeRemainderCenterCofinality.centerClock [subst_comparison_clock, subst_binaryLength, subst_count]

/-- **The fine denominator is at least the binary length of the free external cutoff.** -/
theorem fine_denominator_above (q m d J a K ext extra : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le one (pairFineDenominator q m d J a K ext extra) ⋏
      le (binaryLength ext) (pairFineDenominator q m d J a K ext extra) := by
  have paid := pair_fine_clock (Γ := Γ) q m d J a K ext extra ha
  let A := pw a (num 3)
  let Q := pairFineDenominator q m d J a K ext extra
  let W := PrimeRemainderUniformCenterCap.cap q d J+PrimeRemainderUniformCenterCap.cap m d J
  let X := PrimeRemainderPairFineClock.cutoffDemand q m a Q K ext
  let D := pw Q (succ K)
  let R := sharedRatio A W D X
  have hX : Γ ⊢[PRAAx] le ext (sharedTarget A W D X) :=
    le_trans (le_add_right ext _) (le_add_left X _)
  have hR : Γ ⊢[PRAAx] le (binaryLength (sharedTarget A W D X)) R := by
    show Γ ⊢[PRAAx] le _ (two*(_+_+binaryLength (sharedTarget A W D X)))
    exact le_trans (le_add_left _ _) (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two))
  have hA : Γ ⊢[PRAAx] le one (two*A) := Common.one_le_two_mul A (pw_one_le ha (num 3))
  have hT : Γ ⊢[PRAAx] le (succ R) (SignedGammaSharpPhysicalStep.fineFloor a (succ R)) := by
    show Γ ⊢[PRAAx] le (succ R) ((num 3*A*A)*(two*two)+succ R*(two*A))
    exact le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (succ R) hA)) (le_add_left _ _)
  exact .andI paid.andE₁ (le_trans (binary_length_mono hX)
    (le_trans hR (le_trans (le_succ_self R) (le_trans hT paid.andE₂.andE₁))))

/-- **The centre stage of a configuration is beyond the precision-`r` floor** once the free field
`externalCutoff` is at least `2^{2^r}`. -/
theorem config_centre_stage (s : Inputs) (q : PTm 1) (y r : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt s.geometry.scale y))
    (hExt : Γ ⊢[PRAAx] le (unit (unit r)) (scalarAt s.externalCutoff y)) :
    Γ ⊢[PRAAx] le (PrimeRemainderCenterCofinality.centerClock r (scalarAt q y) (scalarAt s.length y))
      (scalarAt (centerStage s q) y) := by
  let a := scalarAt s.geometry.scale y
  let K := scalarAt (orderedGrid s).order y
  let Q := scalarAt (fineDenominator s) y
  have readS : scalarAt (centerStage s q) y =
      PrimeRemainderChosenMeshChart.centerClock (scalarAt q y) (scalarAt s.length y) a Q K := by
    simp only [centerStage, a, K, Q, scalarAt, subst_chosenCenterClock]
  have readQ : Q = pairFineDenominator (scalarAt s.leftModulus y) (scalarAt s.rightModulus y)
      (scalarAt s.twist y) (scalarAt s.length y) a K (scalarAt s.externalCutoff y)
      (scalarAt (pairFineExtra s.leftModulus s.rightModulus s.twist s.length s.geometry.scale
        (orderedGrid s).order) y) := by
    simp only [Q, a, K, fineDenominator, scalarAt, subst_pairFineDenominator]
  have above := fine_denominator_above (Γ := Γ) (scalarAt s.leftModulus y) (scalarAt s.rightModulus y)
    (scalarAt s.twist y) (scalarAt s.length y) a K (scalarAt s.externalCutoff y)
    (scalarAt (pairFineExtra s.leftModulus s.rightModulus s.twist s.length s.geometry.scale
      (orderedGrid s).order) y) ha
  rw [← readQ] at above
  have hQ : Γ ⊢[PRAAx] le one Q := above.andE₁
  have hr : Γ ⊢[PRAAx] le (unit r) Q :=
    le_trans (binary_length_ge_of_unit _ _ hExt) above.andE₂
  have hP : Γ ⊢[PRAAx] le Q (pw Q (succ K)) :=
    le_congr (one_mul Q) (pw_succ Q K).eqSymm (mul_le_mul_right Q (pw_one_le hQ K))
  have hA : Γ ⊢[PRAAx] le (pw Q (succ K)) (pw a (num 3)*pw Q (succ K)) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (pw_one_le ha (num 3)))
  rw [readS]
  exact centre_stage_paid r (scalarAt q y) (scalarAt s.length y) a Q K (le_trans hr (le_trans hP hA))

/-- **Every node pays the requested centre precision**: the moving configuration read at `(k, x)`
stores its centre beyond `centerClock r q(x) J(x)` once `2^{2^r} ≤ externalCutoff(s₀)(x)`. -/
theorem node_centre_stage (s₀ : Inputs) (t : PTm 1) (k x r : PTm n)
    (hExt : Γ ⊢[PRAAx] le (unit (unit r)) (scalarAt s₀.externalCutoff x)) :
    Γ ⊢[PRAAx] le (PrimeRemainderCenterCofinality.centerClock r (scalarAt s₀.leftModulus x) (scalarAt s₀.length x))
      (scalarAt (centerStage (movingConfig (liftInputs s₀) t) (liftInputs s₀).leftModulus) (pairT k x)) := by
  let c := movingConfig (liftInputs s₀) t
  let X := pairT k x
  have ha : Γ ⊢[PRAAx] le one (scalarAt c.geometry.scale X) := by
    show Γ ⊢[PRAAx] le one (scalarAt (PrimeRemainderAdmissibleScale.chosenNearScale NearRowsCofinal.cutoffCoordinate
      (PrimeRemainderCofinalNearScale.nearExponent t)) X)
    simp only [PrimeRemainderAdmissibleScale.chosenNearScale, scalarAt, pw, subst_ap2, two, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact pw_one_le Common.one_le_two _
  have hE : Γ ⊢[PRAAx] le (unit (unit r)) (scalarAt c.externalCutoff X) :=
    le_congr (.eqRefl _) (at_cutoff_field s₀.externalCutoff k x).eqSymm hExt
  have stage := config_centre_stage c (liftInputs s₀).leftModulus X r ha hE
  have eq : Γ ⊢[PRAAx] PrimeRemainderCenterCofinality.centerClock r
      (scalarAt (scalarAt s₀.leftModulus (sndT (var 0))) X) (scalarAt (scalarAt s₀.length (sndT (var 0))) X) ≐
      PrimeRemainderCenterCofinality.centerClock r (scalarAt s₀.leftModulus x) (scalarAt s₀.length x) := by
    ipra_congr (PrimeRemainderCenterCofinality.centerClock (var 0) (var 1) (var 2) : PTm 3)
      with [(Prf.eqRefl r : Γ ⊢[PRAAx] r ≐ r), at_cutoff_field s₀.leftModulus k x, at_cutoff_field s₀.length k x]
      using [subst_centerClock]
  exact le_congr eq (.eqRefl _) stage

#print axioms fine_denominator_above
#print axioms config_centre_stage
#print axioms node_centre_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCentresStage
