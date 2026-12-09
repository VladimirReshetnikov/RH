import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLevelChangeSmall
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLargeValueSearch
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# The large logarithmic derivative of the principal table at a level with one more prime

Notation of `RHLargeValueSearch`: `P_q = source q J (reportSplitStage q J L + 1)` is the stored
table of `G_q(s) = (s - 1)·L(s, χ₀ mod q)`, a node is `z = chartPoint (vertexCenter J S H j) u`
(`s = a/b + it`), `m = 1 + it` its margin point, `E₀(q) = marginDen q J H` the denominator of the
floor `|P_q(m)| ≥ 3/E₀(q)`, and `largeValueAt q J L S H j u τ` states that a point `w` of the
segment from `m` to `z` has

    |P_q(w)| ≥ 3/(E₀(q)·2^(5τ)),    |P_q'(w)/P_q(w)| ≥ 5τ/3,    |w - m| ≤ 1/2.

The level is changed on the small value at the node, not on the large value: the search of
`RHLargeValueSearch.failed_floor_large` uses the failed floor only through the bound
`|P_q(z)| ≤ 3/F` and the room `E₀(q)·2^(5τ) < F`.

* `small_value_large`: the search at any level `q` from a small value `|P_q(z)| ≤ 3/F` with the
  room `E₀(q)·2^(5τ) < F` (`failed_floor_large` is the case `F = 2^(μ+2)`).
* `large_value_changed_level`: for a prime `d ∤ q`, a small value `|P_q(z)| ≤ N/D` at a node with
  `1/2 ≤ Re s ≤ 1` gives `largeValueAt (q·d) J L S H j u τ`, provided

      `fit`:  `stepError/stepScale + 4N/D ≤ 3/F`   (`RHLevelChangeSmall.node_small_step`),
      `room`: `E₀(q·d)·2^(5τ) < F`,
      `pay`:  the stage payment of the line one at the level `q·d`.

* `failed_floor_changed_level`: the case `q = 1`, with the failed floor
  `|P_1(z)| < 3/2^(μ+2)` of `RHSourceFloorRegion.failedFloorAt` as the small value: a failed
  source floor at modulus 1 gives a large logarithmic derivative of the principal table at the
  prime level `d`, at a point of the same horizontal segment.

Not proved here: `fit`, `room` and `pay` are hypotheses. They are inequalities between explicit
terms; `fit` and `room` together require
`E₀(qd)·2^(5τ)·(cost(qd,J)/2^(k_qd) + (4·cost(q,J)+2)/2^(k_q) + 4N/D) < 3`, i.e. the margin floor
of the level `q·d` must exceed `2^(5τ)` times the accuracy of the tables of both levels. For the
report parameters of the level itself the stage payment has 539 spare bits
(`PrincipalCanonicalCostBound.original_budget`), but the payment of the level `q·d` against the
stage of the level `q` (`E₀(qd)·cost(q,J)·2^(5τ) ≪ 2^(k_q)`) is not derived anywhere. No relation
between the logarithmic derivatives of the two tables at a common point is derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelChangeSearch

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_one_of_dvd_one)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open CountedDiskPrincipalBoundaryGeometry (chart_query_radius)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalOrdinateBand (rate)
open CountedDiskPrincipalPhysicalCoordinates (chart_height)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalHorner (canonical evaluate positive_product qadd qadd_canonical qmul
  qmul_canonical qzero)
open GaussianRationalL1 (rawDen)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded qsub qsub_canonical)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalTranslation (evaluate_congr)
open LargeValueChain (logDeriv)
open PrincipalPrescribedOrdinateCenter (denominator)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalRightUniformDerivative (normCap)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (source)
open QuadraticTaylorSplit (horizon)
open QuarticTaylorCoefficientProgram (anchor)
open ValuePathSegment (segPoint)
open RHLargeValueRecentre (recentredTable recentred_length recentred_evaluation recentred_log_deriv)
open RHLargeValueMargin (marginPoint margin_canonical margin_cap margin_lower node_half node_readback)
open RHLargeValuePower (blockLength block_positive block_pays walk_gain gap_arith slope_arith
  remainder_arith)
open RHLargeValuePacking (foundIndex walkPoint large_log_deriv_terms)
open RHLargeValueSearch (end_fits five_sixths half_fits largeValueAt marginDen scale_back seg_end
  seg_start value_fit walk_count_positive)
open RHLevelChangeSmall (node_small_step stepError stepScale step_scale_positive)
open RHSourceFloorRegion (failedFloorAt failed_bounded)

variable {k : ℕ} {Δ : List (Fm PTm (k+1))}

/-! ### The search from a small value -/

/-- **A large logarithmic derivative from a small value at a node.** The statement of
`RHLargeValueSearch.failed_floor_large` with the failed floor replaced by a bound
`|P_q(z)| ≤ 3/F` and the room `E₀·2^(5τ) < F`. -/
theorem small_value_large (q J L S H j u τ F : PTm (k+1))
    (hq : Δ ⊢[PRAAx] le one q) (hL : Δ ⊢[PRAAx] le (num 8) L) (hS : Δ ⊢[PRAAx] le one S)
    (hH : Δ ⊢[PRAAx] le H (J+num 8)) (hj : Δ ⊢[PRAAx] le j (two*(H*S)))
    (hu : Δ ⊢[PRAAx] bounded u one one) (hτ : Δ ⊢[PRAAx] le one τ)
    (pay : Δ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*
      denominator q J (H+num 4) (rate q J)) (unit (prescribedStage q J L)))
    (hhalf : Δ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) u))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u)))
    (hab : Δ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u))
      (rawDen (chartPoint (vertexCenter J S H j) u)))
    (hF : Δ ⊢[PRAAx] le one F)
    (small : Δ ⊢[PRAAx] bounded (evaluate (source q J (succ (reportSplitStage q J L)))
      (chartPoint (vertexCenter J S H j) u)) (num 3) F)
    (room : Δ ⊢[PRAAx] lt (marginDen q J H*unit (num 5*τ)) F) :
    Δ ⊢[PRAAx] largeValueAt q J L S H j u τ := by
  unfold largeValueAt
  let z := chartPoint (vertexCenter J S H j) u
  let kk := succ (reportSplitStage q J L)
  let m := marginPoint J H z
  let T := recentredTable q J kk m
  let E₀ := marginDen q J H
  let M := normCap q J
  let K := blockLength M E₀ τ
  let N := K*(num 5*τ)
  let c := num 4*K
  let G := pw two (num 5*τ)
  let X := pw c N
  let Y := pw (succ (succ c)) N
  let dd := qsub z m
  let ee := qmul (radiusPoint (num 40) (num 24)) dd
  let hs := qmul (radiusPoint one N) ee
  have box := chart_height J S H j u hS hH hj hu
  have hz := chart_query_radius J S H j u hS hH hj hu
  have cz : Δ ⊢[PRAAx] canonical z := qadd_canonical _ _
  have hK : Δ ⊢[PRAAx] le one K := block_positive M E₀ τ
  have hN : Δ ⊢[PRAAx] le one N := walk_count_positive q J H τ hτ
  have h24 : Δ ⊢[PRAAx] le one (num 24) := Common.one_le_succ (num 23)
  have h40 : Δ ⊢[PRAAx] le one (num 40) := Common.one_le_succ (num 39)
  have h6 : Δ ⊢[PRAAx] le one (num 6) := Common.one_le_succ (num 5)
  have h3 : Δ ⊢[PRAAx] le one (num 3) := Common.one_le_succ (num 2)
  have h48 : Δ ⊢[PRAAx] le one (num 24*two) := Common.one_le_mul _ _ h24 Common.one_le_two
  have hb : Δ ⊢[PRAAx] le one (N*(num 24*two)) := Common.one_le_mul _ _ hN h48
  have hc : Δ ⊢[PRAAx] le one c := Common.one_le_mul _ _ (Common.one_le_succ (num 3)) hK
  have hE₀ : Δ ⊢[PRAAx] le one E₀ := le_trans (Common.one_le_succ _) (le_add_right _ _)
  have hG : Δ ⊢[PRAAx] le one G := unit_positive _
  have hd : Δ ⊢[PRAAx] bounded dd one two := node_half J H z hz box hhalf hab
  have he : Δ ⊢[PRAAx] bounded ee (num 40*one) (num 24*two) :=
    bounded_product _ _ _ _ _ _ h24 Common.one_le_two (radius_bounded _ _ h24) hd
  have hh : Δ ⊢[PRAAx] bounded hs (one*(num 40*one)) (N*(num 24*two)) :=
    bounded_product _ _ _ _ _ _ hN h48 (radius_bounded one N hN) he
  have eEnd : Δ ⊢[PRAAx] segPoint qzero hs N ≐ ee := seg_end N ee hN (qmul_canonical _ _)
  have inside0 : Δ ⊢[PRAAx] bounded (segPoint qzero hs zero) (num 5) (num 6) :=
    bound_congr (seg_start hs).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ zero one (num 5) (num 6) (le_refl one) h6
        (le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _)) MetricTactics.bounded_qzero)
  have insideN : Δ ⊢[PRAAx] bounded (segPoint qzero hs N) (num 5) (num 6) :=
    bound_congr eEnd.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono ee (num 40*one) (num 24*two) (num 5) (num 6) h48 h6 end_fits he)
  have eStart : Δ ⊢[PRAAx] walkPoint (num 24) (num 40) qzero hs zero ≐ qzero :=
    (qmul_congr (.eqRefl _) (seg_start hs)).eqTrans (qmul_zero_right _)
  have eFinish : Δ ⊢[PRAAx] walkPoint (num 24) (num 40) qzero hs N ≐ dd :=
    (qmul_congr (.eqRefl _) eEnd).eqTrans (scale_back dd (qsub_canonical z m))
  have floor := margin_lower q J L H z hq hL hH box pay
  have start : Δ ⊢[PRAAx] lower (evaluate T (walkPoint (num 24) (num 40) qzero hs zero)) (num 3) E₀ :=
    lower_congr ((evaluate_congr (.eqRefl T) eStart).eqTrans
      ((recentred_evaluation q J kk m qzero).eqTrans (evaluate_congr (.eqRefl _)
        (GaussianReciprocalHorner.qadd_zero_right m (margin_canonical J H z))))).eqSymm
      (.eqRefl _) (.eqRefl _) floor
  have smallEnd : Δ ⊢[PRAAx]
      bounded (evaluate T (walkPoint (num 24) (num 40) qzero hs N)) (num 3) F :=
    bound_congr ((evaluate_congr (.eqRefl T) eFinish).eqTrans
      ((recentred_evaluation q J kk m dd).eqTrans (evaluate_congr (.eqRefl _)
        (node_readback J H z cz)))).eqSymm (.eqRefl _) (.eqRefl _) small
  have hY : Δ ⊢[PRAAx] le Y (G*X) := walk_gain K τ
  have hX : Δ ⊢[PRAAx] le one X := pw_one_le hc N
  have res := large_log_deriv_terms T (horizon q J kk) (num 24) (num 40) τ qzero hs M (num 5)
    (one*(num 40*one)) (N*(num 24*two)) c (num 3) E₀ N (num 3) F (num 5) (num 6)
    (recentred_length q J kk m) h24 h40 (margin_cap q J H z kk hq hH box)
    h3 hE₀ hc hb hF h6 five_sixths inside0 insideN hh start smallEnd
    (gap_arith E₀ F G X Y hY hX room) (slope_arith K τ hK)
    (remainder_arith M E₀ G K τ X Y hY (block_pays M E₀ τ) hK hτ)
  let i := foundIndex T (horizon q J kk) (num 24) (num 40) τ qzero hs N
  let w' := walkPoint (num 24) (num 40) qzero hs i
  have val : Δ ⊢[PRAAx] lower (evaluate (source q J kk) (qadd m w')) (num 3*X) (E₀*Y) :=
    lower_congr (recentred_evaluation q J kk m w') (.eqRefl _) (.eqRefl _) res.andE₂.andE₁
  have val' : Δ ⊢[PRAAx] lower (evaluate (source q J kk) (qadd m w')) (num 3) (E₀*G) :=
    lower_weaken _ (num 3) (E₀*G) (num 3*X) (E₀*Y) (Common.one_le_mul _ _ hE₀ hG)
      (Common.one_le_mul _ _ hE₀ (pw_one_le (Common.one_le_succ (succ c)) N))
      (value_fit E₀ G X Y hY) val
  have ld : Δ ⊢[PRAAx] lower (logDeriv (source q J kk) (qadd m w')) (num 40*τ) (num 24*one) :=
    lower_congr (recentred_log_deriv q J kk m w') (.eqRefl _) (.eqRefl _) res.andE₂.andE₂.andE₁
  have off : Δ ⊢[PRAAx] bounded w' one two :=
    bounded_radius_mono w' (num 24*num 5) (num 40*succ (num 5)) one two
      (Common.one_le_mul _ _ h40 (Common.one_le_succ (num 5))) Common.one_le_two half_fits
      res.andE₂.andE₂.andE₂
  exact .andI res.andE₁ (.andI val' (.andI ld off))

/-! ### The level with one more prime -/

/-- **The large value at the level `q·d` from a small value at the level `q`.** See the module
documentation. -/
theorem large_value_changed_level (q d J L S H j u τ N D F : PTm (k+1))
    (hq : Δ ⊢[PRAAx] le one q) (hd : Δ ⊢[PRAAx] prime d) (hnew : Δ ⊢[PRAAx] neg (dvd d q))
    (hL : Δ ⊢[PRAAx] le (num 8) L) (hS : Δ ⊢[PRAAx] le one S)
    (hH : Δ ⊢[PRAAx] le H (J+num 8)) (hj : Δ ⊢[PRAAx] le j (two*(H*S)))
    (hu : Δ ⊢[PRAAx] bounded u one one) (hτ : Δ ⊢[PRAAx] le one τ)
    (pay : Δ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost (q*d) J*
      denominator (q*d) J (H+num 4) (rate (q*d) J)) (unit (prescribedStage (q*d) J L)))
    (hhalf : Δ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) u))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u)))
    (hab : Δ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u))
      (rawDen (chartPoint (vertexCenter J S H j) u)))
    (hD : Δ ⊢[PRAAx] le one D) (hF : Δ ⊢[PRAAx] le one F)
    (small : Δ ⊢[PRAAx] bounded (evaluate (source q J (succ (reportSplitStage q J L)))
      (chartPoint (vertexCenter J S H j) u)) N D)
    (fit : Δ ⊢[PRAAx] le ((stepError q d J L*D+(num 4*N)*stepScale q d J L)*F)
      (num 3*(stepScale q d J L*D)))
    (room : Δ ⊢[PRAAx] lt (marginDen (q*d) J H*unit (num 5*τ)) F) :
    Δ ⊢[PRAAx] largeValueAt (q*d) J L S H j u τ := by
  have hd1 : Δ ⊢[PRAAx] le one d := le_trans Common.one_le_two hd.andE₁
  have hqd : Δ ⊢[PRAAx] le one (q*d) := positive_product _ _ hq hd1
  have above := node_small_step J S H j u q d L N D hq hd hnew hL hS hH hj hu hhalf hab hD small
  have small' := bounded_radius_mono _ _ _ (num 3) F
    (positive_product _ _ (step_scale_positive q d J L) hD) hF fit above
  exact small_value_large (q*d) J L S H j u τ F hqd hL hS hH hj hu hτ pay hhalf hab hF small' room

/-- A prime does not divide one. -/
theorem prime_not_dvd_one (d : PTm (k+1)) (hd : Δ ⊢[PRAAx] prime d) :
    Δ ⊢[PRAAx] neg (dvd d one) :=
  .impI (not_succ_le_self one _ (le_congr (.eqRefl _)
    (eq_one_of_dvd_one (prime_eq_succ_pred hd).wk Prf.hyp0) hd.wk.andE₁))

/-- **From a failed source floor at modulus 1 to a large logarithmic derivative at a prime
level.** -/
theorem failed_floor_changed_level (d J L S H j u τ F : PTm (k+1))
    (hd : Δ ⊢[PRAAx] prime d)
    (hL : Δ ⊢[PRAAx] le (num 8) L) (hS : Δ ⊢[PRAAx] le one S)
    (hH : Δ ⊢[PRAAx] le H (J+num 8)) (hj : Δ ⊢[PRAAx] le j (two*(H*S)))
    (hu : Δ ⊢[PRAAx] bounded u one one) (hτ : Δ ⊢[PRAAx] le one τ)
    (pay : Δ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost (one*d) J*
      denominator (one*d) J (H+num 4) (rate (one*d) J)) (unit (prescribedStage (one*d) J L)))
    (hhalf : Δ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) u))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u)))
    (hab : Δ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u))
      (rawDen (chartPoint (vertexCenter J S H j) u)))
    (hF : Δ ⊢[PRAAx] le one F)
    (failed : Δ ⊢[PRAAx] failedFloorAt one J L S H j u)
    (fit : Δ ⊢[PRAAx] le ((stepError one d J L*unit (meshExponent one J L+two)+
        (num 4*num 3)*stepScale one d J L)*F)
      (num 3*(stepScale one d J L*unit (meshExponent one J L+two))))
    (room : Δ ⊢[PRAAx] lt (marginDen (one*d) J H*unit (num 5*τ)) F) :
    Δ ⊢[PRAAx] largeValueAt (one*d) J L S H j u τ :=
  large_value_changed_level one d J L S H j u τ (num 3) (unit (meshExponent one J L+two)) F
    (le_refl one) hd (prime_not_dvd_one d hd) hL hS hH hj hu hτ pay hhalf hab (unit_positive _) hF
    (failed_bounded failed) fit room

#print axioms small_value_large
#print axioms large_value_changed_level
#print axioms failed_floor_changed_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelChangeSearch
