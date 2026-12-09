import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLevelChangeMultiple
import IPRADerivations.Foundations.NumeralPrimes
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# A small value of the principal table of the modulus one passes to the level 18480

Notation of `RHLevelChangeSmall`: `P_q = source q J (reportSplitStage q J L + 1)` is the stored
table of `G_q(s) = (s - 1)·L(s, χ₀ mod q)`, `k_q = prescribedStage q J L` its stage, `cost q J` the
numerator of its accuracy, and a node is `z = chartPoint (vertexCenter J S H j) w` with
`1/2 ≤ Re s ≤ 1`.

The level is the term

    towerLevel = 1·2·3·5·7·11·8        (`tower_level_eq`: it is the numeral 18480),

reached by the chain `1 → 2 → 6 → 30 → 210 → 2310 → 18480`: five steps with a new prime
(`RHLevelChangeSmall.node_small_step`; `2, 3, 5, 7, 11` are prime by
`NumeralPrimes.prime_num` and do not divide the previous level by `NumeralPrimes.not_dvd_num`)
and one step with `m = 8 ∣ 2310^3` (`RHLevelChangeMultiple.node_small_multiple`, `eight_dvd`).

The accuracies are made uniform. Let `C` and `W ≥ 1` be terms with

    cost q J + 1 ≤ C    and    W ≤ 2^(k_q)        at the levels `q` of the chain.

* `prime_step_uniform`: `|P_q(z)| ≤ a·C/W` gives `|P_{qd}(z)| ≤ (5 + 4a)·C/W` for a prime `d ∤ q`
  (the accuracy `cost(qd)/2^(k_qd) + (4 cost(q) + 2)/2^(k_q)` of the step is at most `5C/W`, and
  the sampled Euler factor is at most `4`).
* `multiple_step_uniform`: `|P_r(z)| ≤ a·C/W` gives `|P_{rm}(z)| ≤ (2 + a)·C/W` for `m ∣ r^t`.
* `tower_small`: `|P_1(z)| ≤ 3C/W` gives `|P_18480(z)| ≤ 4779·C/W`
  (`3 → 17 → 73 → 297 → 1193 → 4777 → 4779`).

Not proved here: the two bounds on `C` and `W` are hypotheses of `tower_small`, as rules over
the levels `q ≤ towerLevel` and `q ≥ 1`; `RHLevelTowerBudget.cost_cap` and
`RHLevelTowerBudget.stage_mono` discharge them for `C = costCap towerLevel J`,
`W = 2^(k_1)` (`RHLevelTowerLarge`). Only an upper bound passes along the chain.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelTowerChain

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open PrincipalPrescribedCofinalComparison (cost)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)
open RHLevelChangeSmall (node_small_step stepError stepScale step_scale_positive)
open RHLevelChangeMultiple (node_small_multiple multipleError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The levels of the chain -/

abbrev level2 : PTm n := one*two
abbrev level6 : PTm n := level2*num 3
abbrev level30 : PTm n := level6*num 5
abbrev level210 : PTm n := level30*num 7
abbrev level2310 : PTm n := level210*num 11

/-- The level `18480 = 1·2·3·5·7·11·8`. -/
abbrev towerLevel : PTm n := level2310*num 8

theorem level2_eq : Γ ⊢[PRAAx] (one*two : PTm n) ≐ num 2 := by ipra_ring

theorem level6_eq : Γ ⊢[PRAAx] (one*two*num 3 : PTm n) ≐ num 6 := by ipra_ring

theorem level30_eq : Γ ⊢[PRAAx] (one*two*num 3*num 5 : PTm n) ≐ num 30 := by ipra_ring

theorem level210_eq : Γ ⊢[PRAAx] (one*two*num 3*num 5*num 7 : PTm n) ≐ num 210 := by ipra_ring

/-- The level is the numeral `18480`. -/
theorem tower_level_eq :
    Γ ⊢[PRAAx] (one*two*num 3*num 5*num 7*num 11*num 8 : PTm n) ≐ num 18480 := by ipra_ring

/-- `18480 + 1 ≤ 2^15`. -/
theorem tower_cap : Γ ⊢[PRAAx] le (succ (towerLevel : PTm n)) (unit (num 15)) :=
  le_congr (.eqRefl _) (pw_numeral 2 15).eqSymm (by ipra_le! : Γ ⊢[PRAAx] le _ (num 32768))

/-- `q ≤ q·d` for `d ≥ 1`. -/
theorem le_mul_pos (q d : PTm n) (hd : Γ ⊢[PRAAx] le one d) : Γ ⊢[PRAAx] le q (q*d) :=
  le_congr (Common.mul_one_right q) (.eqRefl _) (mul_le_mul_left q hd)

theorem tower_positive : Γ ⊢[PRAAx] le one (towerLevel : PTm n) := by ipra_pos

/-- A numeral `j` with `p mod j ≠ 0` does not divide a term equal to the numeral `p`. -/
theorem not_dvd_level (p j : ℕ) (x : PTm n) (hj : 1 ≤ j) (hr : p % j ≠ 0)
    (hx : Γ ⊢[PRAAx] x ≐ num p) : Γ ⊢[PRAAx] neg (dvd (num j) x) :=
  .impI (not_dvd_num p j hj hr (.eqRefl _)
    ((congrAp2 remF hx.wk (.eqRefl _)).eqSymm.eqTrans Prf.hyp0))

/-- `x^3 = (x·x)·x`. -/
theorem pw_three (x : PTm n) : Γ ⊢[PRAAx] pw x (num 3) ≐ (x*x)*x :=
  (pw_succ x two).eqTrans
    (congrMul ((pw_succ x one).eqTrans (congrMul (pw_one x) (.eqRefl x))) (.eqRefl x))

/-- `8 ∣ 2310^3`. -/
theorem eight_dvd : Γ ⊢[PRAAx] dvd (num 8) (pw (level2310 : PTm n) (num 3)) :=
  dvd_of_eq (d' := num 7) ((pw_three _).eqTrans
    (by ipra_ring : Γ ⊢[PRAAx] ((level2310 : PTm n)*level2310)*level2310 ≐
      succ (num 7)*(num 1155*num 1155*num 1155)))

/-! ### The uniform accuracies -/

/-- The accuracy of a prime step is at most `5C/W`. -/
theorem prime_step_arith (c c' U U' W C a : PTm n)
    (hc : Γ ⊢[PRAAx] le (succ c) C) (hc' : Γ ⊢[PRAAx] le c' C)
    (hU : Γ ⊢[PRAAx] le W U) (hU' : Γ ⊢[PRAAx] le W U') :
    Γ ⊢[PRAAx] le (((c'*U+(one+((one+c)+num 3*c))*U')*W+(num 4*(a*C))*(U'*U))*W)
      (((num 5+num 4*a)*C)*((U'*U)*W)) := by
  ipra_le sl (mul_le_mul_left (U*W) (Common.mul_le_mul hc' hU')) +
    4*sl (mul_le_mul_left (U'*W) (Common.mul_le_mul hc hU)) + 2*sl (zero_le (U'*W*W))

/-- The accuracy of a step to a multiple is at most `2C/W`. -/
theorem multiple_step_arith (c c' U U' W C a : PTm n)
    (hc : Γ ⊢[PRAAx] le (succ c) C) (hc' : Γ ⊢[PRAAx] le c' C)
    (hU : Γ ⊢[PRAAx] le W U) (hU' : Γ ⊢[PRAAx] le W U') :
    Γ ⊢[PRAAx] le (((c'*U+(one+c)*U')*W+(a*C)*(U'*U))*W) (((two+a)*C)*((U'*U)*W)) := by
  ipra_le sl (mul_le_mul_left (U*W) (Common.mul_le_mul hc' hU')) +
    sl (mul_le_mul_left (U'*W) (Common.mul_le_mul hc hU))

section Node

variable (J S H j w : PTm n)

/-- **One more prime, with uniform accuracy**: `|P_q(z)| ≤ a·C/W` gives
`|P_{qd}(z)| ≤ (5 + 4a)·C/W`. -/
theorem prime_step_uniform (q d L a C W : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] prime d) (hnew : Γ ⊢[PRAAx] neg (dvd d q))
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w))
      (rawDen (chartPoint (vertexCenter J S H j) w)))
    (hW : Γ ⊢[PRAAx] le one W)
    (hc : Γ ⊢[PRAAx] le (succ (cost q J)) C) (hc' : Γ ⊢[PRAAx] le (succ (cost (q*d) J)) C)
    (hU : Γ ⊢[PRAAx] le W (unit (prescribedStage q J L)))
    (hU' : Γ ⊢[PRAAx] le W (unit (prescribedStage (q*d) J L)))
    (small : Γ ⊢[PRAAx] bounded (evaluate (source q J (succ (reportSplitStage q J L)))
      (chartPoint (vertexCenter J S H j) w)) (a*C) W) :
    Γ ⊢[PRAAx] bounded (evaluate (source (q*d) J (succ (reportSplitStage (q*d) J L)))
      (chartPoint (vertexCenter J S H j) w)) ((num 5+num 4*a)*C) W :=
  bounded_radius_mono _ _ _ _ W (positive_product _ _ (step_scale_positive q d J L) hW) hW
    (prime_step_arith (cost q J) (cost (q*d) J) (unit (prescribedStage q J L))
      (unit (prescribedStage (q*d) J L)) W C a hc (le_trans (le_succ_self _) hc') hU hU')
    (node_small_step J S H j w q d L (a*C) W hq hd hnew hL hS hH hj hw hhalf hab hW small)

/-- **A multiple with the same primes, with uniform accuracy**: `|P_r(z)| ≤ a·C/W` gives
`|P_{rm}(z)| ≤ (2 + a)·C/W` when `m ∣ r^t`. -/
theorem multiple_step_uniform (r m t L a C W : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (hm : Γ ⊢[PRAAx] le one m) (hdiv : Γ ⊢[PRAAx] dvd m (pw r t))
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w))
      (rawDen (chartPoint (vertexCenter J S H j) w)))
    (hW : Γ ⊢[PRAAx] le one W)
    (hc : Γ ⊢[PRAAx] le (succ (cost r J)) C) (hc' : Γ ⊢[PRAAx] le (succ (cost (r*m) J)) C)
    (hU : Γ ⊢[PRAAx] le W (unit (prescribedStage r J L)))
    (hU' : Γ ⊢[PRAAx] le W (unit (prescribedStage (r*m) J L)))
    (small : Γ ⊢[PRAAx] bounded (evaluate (source r J (succ (reportSplitStage r J L)))
      (chartPoint (vertexCenter J S H j) w)) (a*C) W) :
    Γ ⊢[PRAAx] bounded (evaluate (source (r*m) J (succ (reportSplitStage (r*m) J L)))
      (chartPoint (vertexCenter J S H j) w)) ((two+a)*C) W :=
  bounded_radius_mono _ _ _ _ W (positive_product _ _ (step_scale_positive r m J L) hW) hW
    (multiple_step_arith (cost r J) (cost (r*m) J) (unit (prescribedStage r J L))
      (unit (prescribedStage (r*m) J L)) W C a hc (le_trans (le_succ_self _) hc') hU hU')
    (node_small_multiple J S H j w r m t L (a*C) W hr hm hdiv hL hS hH hj hw hhalf hab hW small)

/-- **The small value at the level 18480.** `|P_1(z)| ≤ 3C/W` at a node with `1/2 ≤ Re s ≤ 1`
gives `|P_18480(z)| ≤ 4779·C/W` at the same node, when `cost q J + 1 ≤ C` and `W ≤ 2^(k_q)` at
the levels of the chain. -/
theorem tower_small (L C W : PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w))
      (rawDen (chartPoint (vertexCenter J S H j) w)))
    (hW : Γ ⊢[PRAAx] le one W)
    (hc : ∀ q : PTm n, (Γ ⊢[PRAAx] le q towerLevel) → (Γ ⊢[PRAAx] le (succ (cost q J)) C))
    (hU : ∀ q : PTm n, (Γ ⊢[PRAAx] le one q) → (Γ ⊢[PRAAx] le W (unit (prescribedStage q J L))))
    (small : Γ ⊢[PRAAx] bounded (evaluate (source one J (succ (reportSplitStage one J L)))
      (chartPoint (vertexCenter J S H j) w)) (num 3*C) W) :
    Γ ⊢[PRAAx] bounded (evaluate (source towerLevel J (succ (reportSplitStage towerLevel J L)))
      (chartPoint (vertexCenter J S H j) w)) (num 4779*C) W :=
  let step (q d a : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hqd : Γ ⊢[PRAAx] le one (q*d))
      (lq : Γ ⊢[PRAAx] le q towerLevel) (lqd : Γ ⊢[PRAAx] le (q*d) towerLevel)
      (pd : Γ ⊢[PRAAx] prime d) (nd : Γ ⊢[PRAAx] neg (dvd d q))
      (s : Γ ⊢[PRAAx] bounded (evaluate (source q J (succ (reportSplitStage q J L)))
        (chartPoint (vertexCenter J S H j) w)) (a*C) W) :=
    prime_step_uniform J S H j w q d L a C W hq pd nd hL hS hH hj hw hhalf hab hW
      (hc q lq) (hc (q*d) lqd) (hU q hq) (hU (q*d) hqd) s
  let s1 := step one two (num 3) (by ipra_pos) (by ipra_pos) (by ipra_le!) (by ipra_le!)
    (prime_num 2 1 (by norm_num) (by norm_num) (by decide))
    (not_dvd_level 1 2 one (by norm_num) (by decide) (.eqRefl _)) small
  let s2 := step level2 (num 3) _ (by ipra_pos) (by ipra_pos) (by ipra_le!) (by ipra_le!)
    (prime_num 3 1 (by norm_num) (by norm_num) (by decide))
    (not_dvd_level 2 3 _ (by norm_num) (by decide) level2_eq) s1
  let s3 := step level6 (num 5) _ (by ipra_pos) (by ipra_pos) (by ipra_le!) (by ipra_le!)
    (prime_num 5 2 (by norm_num) (by norm_num) (by decide))
    (not_dvd_level 6 5 _ (by norm_num) (by decide) level6_eq) s2
  let s4 := step level30 (num 7) _ (by ipra_pos) (by ipra_pos) (by ipra_le!) (by ipra_le!)
    (prime_num 7 2 (by norm_num) (by norm_num) (by decide))
    (not_dvd_level 30 7 _ (by norm_num) (by decide) level30_eq) s3
  let s5 := step level210 (num 11) _ (by ipra_pos) (by ipra_pos) (by ipra_le!) (by ipra_le!)
    (prime_num 11 3 (by norm_num) (by norm_num) (by decide))
    (not_dvd_level 210 11 _ (by norm_num) (by decide) level210_eq) s4
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (multiple_step_uniform J S H j w level2310 (num 8) (num 3) L _ C W (by ipra_pos) (by ipra_pos)
      eight_dvd hL hS hH hj hw hhalf hab hW (hc level2310 (by ipra_le!))
      (hc towerLevel (le_refl _)) (hU level2310 (by ipra_pos)) (hU towerLevel tower_positive) s5)

end Node

#print axioms eight_dvd
#print axioms prime_step_uniform
#print axioms multiple_step_uniform
#print axioms tower_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelTowerChain
