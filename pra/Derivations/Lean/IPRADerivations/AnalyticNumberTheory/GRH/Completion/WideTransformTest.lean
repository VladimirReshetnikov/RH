import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideTransformCharts

/-!
# The off-axis test from a vertical chain of charts

Notation of `WideTransformCharts`. The final quadrature (weights `w`, arguments `a`, window
`N = Nw(X)`, degree `d = Dg(X)`, datum `X`) has the moment table against the final germ `C` at
precision `P ≥ 5(d+1)`, and `C` has the cap `B` on the disk of radius four. The vertical chain has
`T = Tp(X)` steps; at the stage `t ≤ T` its window chart is `W_t(z) = F^{c(t)}(2i z)`
(`windowChart phases w a Nw Dg`) and its germ chart is an arbitrary polynomial `Q_t`
(`Q : PTm 3`, in the variables `(stage, demand, datum)`), with cap `Aq` on `|z| ≤ 3/4`.

`germ_test_of_chain`: `OffAxisTest.germTest` for the phases of the last stage
(`finalPhase phases Tp`, i.e. `c_i = phases(i, (T, X))`), the germ `Q_T` and the exit point
`z* = -i·(4+0)/8` of the last chart (which is the point `h = 1` of the rotated window,
`WideTransformCharts.exit_point`), from:

* (a) `big`: `|Q_T(z*)| ≥ 2(B+1)+3`;
* (b) the germ family and the window overlaps on the backward schedule, `germInputs`
  (`germStageBody`): at every stage `t < T` with the demand `k` of the stage `t+1` and
  `p = D(t,k,x)`, the lengths of `Q_t`, `Q_{t+1}` (degree `d`), the cap `|Q_t| ≤ Aq` on
  `|z| ≤ 3/4`, the overlaps `chartOverlap W_{t+1} W_t (k+2)` and `chartOverlap Q_{t+1} Q_t (k+2)`,
  and the clock `stepDemand (Aw + Aq) d k ≤ p`; at the stage `T` the length and cap of `Q_T` and
  `stepDemand (Aw + Aq_T) d 0 ≤ K`;
* (c) the window caps: discharged (`WideTransformCharts.window_chart_cap`) from the final moment
  table, the germ cap, positivity, `2(B+1) ≤ Aw` and phases of norm at most one at every stage
  (`phasesBound`);
* (d) `base`: the table of `(W_0, Q_0)` at the backward-computed demand `horizon D T K 0 X`.

The agreement within one at the test point is proved: the chain (`WideTransformChain.chain_exit`)
gives `|W_T(z*) - Q_T(z*)| ≤ 1/4`.

Not proved here, and open: (a); the germ part of (b) (lengths, caps, overlaps of the `Q_t`: the
L-function side); the window overlaps `chartOverlap W_{t+1} W_t (k+2)` (an approximate vertical
translation of the rotated window: with exact phases `c_i(t) = e^{iτ_t a_i}` the two charts differ
only by the truncation of `E_{d+1}`, which positivity does not control; this inequality is not in
the brief's list and is the one of the chain that fails to be available); the clock inequalities
(a property of the schedule `D`); (d), which on the real axis (`c_i(0) = 1`, `Q_0` the chart of the
final germ `C`) is the final moment table read in the vertical chart (dilation by `2i` costs `d+1`
bits) at the precision `horizon D T K 0 X ≈ 2^(9T)(K + L + 6 + ℓ/511)`; and `phasesBound`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideTransformTest

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianPositiveRealArithmetic (positiveTerms subst_positiveTerms)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation)
open GaussianRationalPolynomialExponential (scalarBody)
open GaussianRationalSyntheticDivision (qmul_congr)
open FinitePolePilotBox (phaseBounds)
open FinitePolePilotChain (diskCap subst_diskCap)
open FinitePolePilotTransfer (coefficientRows subst_coefficientRows chartOverlap)
open OffAxisTest (phasedWeight phased_weight_at germTest testLevel)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients subst_canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length)
open PrimeRemainderPositiveLaplaceMoments (shiftedBody shiftedPrefix shifted_entry)
open WideTransformCap (rotated_value_one subst_phaseBounds)
open WideTransformPair (stepDemand)
open WideTransformChain (pairStageBody pairInputs pairObservation chain_exit)
open WideTransformCharts (chartScale exitTurn exitShift exitPoint exit_point exit_turn_bound exit_shift_bound
  lift lift_eq onDatum on_datum windowChart window_chart_at rotatedPolynomial window_chart_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The phases of the last stage -/

/-- The phases of the stage `Tp(X)`, as a program of the node and the datum `X`. -/
def finalPhase (phases : PTm 2) (Tp : PTm 1) : PTm 2 :=
  Syn.subst ![var 0, pairT (inst1 Tp (var 1)) (var 1)] phases

theorem final_phase_at (phases : PTm 2) (Tp : PTm 1) (i X : PTm n) :
    inst2 (finalPhase phases Tp) i X = inst2 phases i (pairT (inst1 Tp X) X) := by
  simp only [finalPhase,inst2,Syn.subst_subst]
  congr 1
  funext k
  fin_cases k <;> simp

private theorem final_entry (phases w a : PTm 2) (Tp : PTm 1) (i J T X : PTm n)
    (hT : Γ ⊢[PRAAx] T ≐ inst1 Tp X) :
    Γ ⊢[PRAAx] inst2 (shiftedBody (phasedWeight phases (lift w)) (lift a)) i (pairT J (pairT T X)) ≐
      inst2 (shiftedBody (phasedWeight (finalPhase phases Tp) w) a) i (pairT J X) := by
  have left := shifted_entry (Γ := Γ) (phasedWeight phases (lift w)) (lift a) i J (pairT T X)
  have right := shifted_entry (Γ := Γ) (phasedWeight (finalPhase phases Tp) w) a i J X
  rw [phased_weight_at] at left right
  rw [final_phase_at] at right
  exact left.eqTrans ((qmul_congr (qmul_congr (congrInst2 phases (.eqRefl _) (congrPairT hT (.eqRefl _)))
    (lift_eq w i T X)) (sum_index_congr scalarBody (.eqRefl J) (lift_eq a i T X))).eqTrans right.eqSymm)

/-- The rotated window of the last stage, read through the lift, is the rotated window of the
off-axis test with the phases `finalPhase phases Tp`. -/
theorem final_window_eq (phases w a : PTm 2) (Tp : PTm 1) (N J X : PTm n) :
    Γ ⊢[PRAAx] shiftedPrefix (phasedWeight phases (lift w)) (lift a) N J (pairT (inst1 Tp X) X) ≐
      shiftedPrefix (phasedWeight (finalPhase phases Tp) w) a N J X := by
  unfold shiftedPrefix
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  refine .allI (.impI ?_)
  simpa only [Syn.shift,subst_pairT,subst_inst1] using
    final_entry (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) phases w a Tp (var 0) (Syn.shift J)
      (inst1 Tp (Syn.shift X)) (Syn.shift X) (.eqRefl _)

/-! ### The stage inputs with the window chart discharged -/

/-- The inputs of one stage of the chain other than the length and the cap of the window chart. -/
def germStageBody (W Q Dg Aw Aq : PTm 3) (D : PR 3) (t k x : PTm n) : Fm PTm n :=
  let p := ap3 D t k x
  (length (inst3 Q t p x) ≐ succ (inst3 Dg t p x)) ⋏
  (length (inst3 Q (succ t) k x) ≐ succ (inst3 Dg (succ t) k x)) ⋏
  diskCap (inst3 Q t p x) (num 3) (num 4) (inst3 Aq t p x) one ⋏
  chartOverlap (inst3 W (succ t) k x) (inst3 W t p x) (k+two) ⋏
  chartOverlap (inst3 Q (succ t) k x) (inst3 Q t p x) (k+two) ⋏
  le (stepDemand (inst3 Aw t p x+inst3 Aq t p x) (inst3 Dg t p x) k) p

private theorem chart_length (phases w a : PTm 2) (Nw Dg : PTm 1) (t p X : PTm n) :
    Γ ⊢[PRAAx] length (inst3 (windowChart phases w a Nw Dg) t p X) ≐ succ (inst3 (onDatum Dg) t p X) := by
  rw [window_chart_at,on_datum]
  exact dilated_length _ _ _

/-- One stage: the germ inputs and the data of the final quadrature give the full stage inputs. -/
theorem stage_body_of (phases w a : PTm 2) (Nw Dg Aw : PTm 1) (Q Aq : PTm 3) (D : PR 3) (t k X C B P : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms w (inst1 Nw X) X) (ha : Γ ⊢[PRAAx] positiveTerms a (inst1 Nw X) X)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (inst1 Dg X))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients C (inst1 Dg X) (succ (inst1 Dg X)))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows w a (inst1 Nw X) (inst1 Dg X) X C P)
    (hP : Γ ⊢[PRAAx] le (num 5*succ (inst1 Dg X)) P)
    (hA : Γ ⊢[PRAAx] le (two*(B+one)) (inst1 Aw X))
    (hc : Γ ⊢[PRAAx] phaseBounds phases (inst1 Nw X) (pairT t X))
    (body : Γ ⊢[PRAAx] germStageBody (windowChart phases w a Nw Dg) Q (onDatum Dg) (onDatum Aw) Aq D t k X) :
    Γ ⊢[PRAAx] pairStageBody (windowChart phases w a Nw Dg) Q (onDatum Dg) (onDatum Aw) Aq D t k X := by
  let p := ap3 D t k X
  have cap : Γ ⊢[PRAAx] diskCap (inst3 (windowChart phases w a Nw Dg) t p X) (num 3) (num 4)
      (inst3 (onDatum Aw) t p X) one := by
    rw [window_chart_at,on_datum]
    exact window_chart_cap phases w a _ _ t X C B P _ hw ha hC hcan germ rows hP hc hA
  have r1 := body.andE₂
  have r2 := r1.andE₂
  have r3 := r2.andE₂
  have r4 := r3.andE₂
  exact .andI (chart_length phases w a Nw Dg t p X) (.andI body.andE₁
    (.andI (chart_length phases w a Nw Dg (succ t) k X) (.andI r1.andE₁ (.andI cap (.andI r2.andE₁
      (.andI r3.andE₁ (.andI r4.andE₁ r4.andE₂)))))))

/-- The stage inputs on the backward schedule, with the window charts discharged. -/
theorem chart_inputs (phases w a : PTm 2) (Nw Dg Aw : PTm 1) (Q Aq : PTm 3) (D : PR 3) (T K X C B P : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms w (inst1 Nw X) X) (ha : Γ ⊢[PRAAx] positiveTerms a (inst1 Nw X) X)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (inst1 Dg X))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients C (inst1 Dg X) (succ (inst1 Dg X)))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows w a (inst1 Nw X) (inst1 Dg X) X C P)
    (hP : Γ ⊢[PRAAx] le (num 5*succ (inst1 Dg X)) P)
    (hA : Γ ⊢[PRAAx] le (two*(B+one)) (inst1 Aw X))
    (phasesBound : Γ ⊢[PRAAx] .all (phaseBounds phases (inst1 Nw (Syn.shift X)) (pairT (var 0) (Syn.shift X))))
    (germInputs : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift T) ⟶
      germStageBody (windowChart phases w a Nw Dg) Q (onDatum Dg) (onDatum Aw) Aq D (var 0)
        (horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift X)) (Syn.shift X))) :
    Γ ⊢[PRAAx] pairInputs (windowChart phases w a Nw Dg) Q (onDatum Dg) (onDatum Aw) Aq D T K X := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift T) :: Γ.map Fm.shift
  have body : Δ ⊢[PRAAx] germStageBody (windowChart phases w a Nw Dg) Q (onDatum Dg) (onDatum Aw) Aq D (var 0)
      (horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift X)) (Syn.shift X) :=
    germInputs.allOpen.wk.impE Prf.hyp0
  have hc : Δ ⊢[PRAAx] phaseBounds phases (inst1 Nw (Syn.shift X)) (pairT (var 0) (Syn.shift X)) :=
    phasesBound.allOpen.wk
  have hw' : Δ ⊢[PRAAx] positiveTerms w (inst1 Nw (Syn.shift X)) (Syn.shift X) := by
    simpa only [Fm.shift,Syn.shift,subst_positiveTerms,subst_inst1] using hw.shift.wk
  have ha' : Δ ⊢[PRAAx] positiveTerms a (inst1 Nw (Syn.shift X)) (Syn.shift X) := by
    simpa only [Fm.shift,Syn.shift,subst_positiveTerms,subst_inst1] using ha.shift.wk
  have hC' : Δ ⊢[PRAAx] length (Syn.shift C) ≐ succ (inst1 Dg (Syn.shift X)) := by
    simpa only [Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ,subst_inst1] using hC.shift.wk
  have hcan' : Δ ⊢[PRAAx] canonicalCoefficients (Syn.shift C) (inst1 Dg (Syn.shift X)) (succ (inst1 Dg (Syn.shift X))) := by
    simpa only [Fm.shift,Syn.shift,subst_canonicalCoefficients,PTm.subst_succ,subst_inst1] using hcan.shift.wk
  have germ' : Δ ⊢[PRAAx] diskCap (Syn.shift C) (num 4) one (Syn.shift B) one := by
    simpa only [Fm.shift,Syn.shift,subst_diskCap,PTm.subst_num,PTm.subst_succ,PTm.subst_zero] using germ.shift.wk
  have rows' : Δ ⊢[PRAAx] coefficientRows w a (inst1 Nw (Syn.shift X)) (inst1 Dg (Syn.shift X)) (Syn.shift X)
      (Syn.shift C) (Syn.shift P) := by
    simpa only [Fm.shift,Syn.shift,subst_coefficientRows,subst_inst1] using rows.shift.wk
  have hP' : Δ ⊢[PRAAx] le (num 5*succ (inst1 Dg (Syn.shift X))) (Syn.shift P) := by
    simpa only [Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_num,PTm.subst_succ,subst_inst1] using hP.shift.wk
  have hA' : Δ ⊢[PRAAx] le (two*(Syn.shift B+one)) (inst1 Aw (Syn.shift X)) := by
    simpa only [Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,subst_inst1]
      using hA.shift.wk
  exact stage_body_of phases w a Nw Dg Aw Q Aq D (var 0) _ (Syn.shift X) (Syn.shift C) (Syn.shift B) (Syn.shift P)
    hw' ha' hC' hcan' germ' rows' hP' hA' hc body

/-! ### The off-axis test -/

/-- **The off-axis test from the chain.** Under (a)–(d) of the module doc, `germTest` holds for
the phases of the last stage, the germ `Q_T` and the exit point of the last chart. -/
theorem germ_test_of_chain (phases w a : PTm 2) (Nw Dg Aw Tp : PTm 1) (Q Aq : PTm 3) (D : PR 3)
    (X C B P K : PTm n)
    -- the final quadrature and its germ on the real axis
    (hw : Γ ⊢[PRAAx] positiveTerms w (inst1 Nw X) X) (ha : Γ ⊢[PRAAx] positiveTerms a (inst1 Nw X) X)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (inst1 Dg X))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients C (inst1 Dg X) (succ (inst1 Dg X)))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows w a (inst1 Nw X) (inst1 Dg X) X C P)
    (hP : Γ ⊢[PRAAx] le (num 5*succ (inst1 Dg X)) P)
    -- (c) the window caps
    (hA : Γ ⊢[PRAAx] le (two*(B+one)) (inst1 Aw X))
    (phasesBound : Γ ⊢[PRAAx] .all (phaseBounds phases (inst1 Nw (Syn.shift X)) (pairT (var 0) (Syn.shift X))))
    -- (b) the germ family and the window overlaps
    (germInputs : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (inst1 Tp X)) ⟶
      germStageBody (windowChart phases w a Nw Dg) Q (onDatum Dg) (onDatum Aw) Aq D (var 0)
        (horizon D (Syn.shift (inst1 Tp X)) (Syn.shift K) (succ (var 0)) (Syn.shift X)) (Syn.shift X)))
    (hQT : Γ ⊢[PRAAx] length (inst3 Q (inst1 Tp X) K X) ≐ succ (inst1 Dg X))
    (capQT : Γ ⊢[PRAAx] diskCap (inst3 Q (inst1 Tp X) K X) (num 3) (num 4) (inst3 Aq (inst1 Tp X) K X) one)
    (final : Γ ⊢[PRAAx] le (stepDemand (inst1 Aw X+inst3 Aq (inst1 Tp X) K X) (inst1 Dg X) zero) K)
    -- (d) the starting agreement
    (base : Γ ⊢[PRAAx] pairObservation (windowChart phases w a Nw Dg) Q (onDatum Dg) zero
      (horizon D (inst1 Tp X) K zero X) X)
    -- (a) the lower bound of the last germ at the exit point
    (big : Γ ⊢[PRAAx] lower (evaluate (inst3 Q (inst1 Tp X) K X) exitPoint) (testLevel B) one) :
    Γ ⊢[PRAAx] germTest (finalPhase phases Tp) w a (inst1 Nw X) (succ (inst1 Dg X)) X
      (inst3 Q (inst1 Tp X) K X) exitPoint B := by
  let T := inst1 Tp X
  let W := windowChart phases w a Nw Dg
  have inputs := chart_inputs phases w a Nw Dg Aw Q Aq D T K X C B P hw ha hC hcan germ rows hP hA phasesBound
    germInputs
  have hc : Γ ⊢[PRAAx] phaseBounds phases (inst1 Nw X) (pairT T X) := by
    simpa only [subst_phaseBounds,subst_inst1,subst_pairT,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using
      phasesBound.allE T
  have hW : Γ ⊢[PRAAx] length (inst3 W T K X) ≐ succ (inst3 (onDatum Dg) T K X) := by
    rw [window_chart_at,on_datum]
    exact dilated_length _ _ _
  have capW : Γ ⊢[PRAAx] diskCap (inst3 W T K X) (num 3) (num 4) (inst3 (onDatum Aw) T K X) one := by
    rw [window_chart_at,on_datum]
    exact window_chart_cap phases w a _ _ T X C B P _ hw ha hC hcan germ rows hP hc hA
  have hQ' : Γ ⊢[PRAAx] length (inst3 Q T K X) ≐ succ (inst3 (onDatum Dg) T K X) := by
    rw [on_datum]; exact hQT
  have final' : Γ ⊢[PRAAx] le (stepDemand (inst3 (onDatum Aw) T K X+inst3 Aq T K X) (inst3 (onDatum Dg) T K X) zero) K := by
    rw [on_datum,on_datum]; exact final
  have near := chain_exit W Q (onDatum Dg) (onDatum Aw) Aq D T K X zero exitTurn exitShift inputs base hW hQ' capW
    capQT final' exit_turn_bound exit_shift_bound
  have value : Γ ⊢[PRAAx] evaluate (inst3 W T K X) exitPoint ≐
      shiftedPrefix (phasedWeight (finalPhase phases Tp) w) a (inst1 Nw X) (succ (inst1 Dg X)) X := by
    rw [window_chart_at]
    exact (dilation_evaluation _ _ _ _ (buffer_length _ _ _ _ _)).eqTrans
      ((GaussianRationalTranslation.evaluate_congr (.eqRefl _) exit_point).eqTrans
        ((rotated_value_one phases (lift w) (lift a) _ _ _).eqTrans (final_window_eq phases w a Tp _ _ X)))
  refine .andI big ?_
  exact distance_congr value (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (unit_positive _) (le_refl one) (mul_le_mul_left one (unit_positive _)) near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideTransformTest
