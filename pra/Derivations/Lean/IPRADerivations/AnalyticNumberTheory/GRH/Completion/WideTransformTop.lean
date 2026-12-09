import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideTransformTest

/-!
# The finite pole contradiction with the off-axis agreement carried by a chain

`OffAxisTest.germ_test_contradiction` derives every formula from the hypotheses of the finite
continuation step and the off-axis test `germTest`, whose agreement clause was an open input.
`chain_contradiction` replaces `germTest` by the data of `WideTransformTest.germ_test_of_chain`:

* the final quadrature (weights `w`, arguments `a`, window `N = Nw(X)`, degree `d = Dg(X)`,
  datum `X`) with positivity, the final germ `C` (length, canonical coefficients, cap `B` on the
  disk of radius four) and the moment table at precision `P ≥ 5(d+1)`: from these the inner-disk
  agreement at `P - (d+1)` of `FinitePolePilotBox.witness_contradiction` is derived here
  (`FinitePolePilotTransfer.disk_of_coefficients`), as `NodeSourceChain.pos_observed_pole_contradiction`
  does at its last stage;
* the hypotheses (a)–(d) of `germ_test_of_chain`.

The window agreement at the test point and the window caps are proved. The new analytic inputs
are only: (a) `big`, the lower bound `|Q_T(z*)| ≥ 2(B+1)+3` of the last germ at the exit point;
(b) the germ family `Q_t` (lengths, caps `Aq`, overlaps) inside `germInputs`, `hQT`, `capQT`;
the window overlaps `chartOverlap W_{t+1} W_t (k+2)` inside `germInputs` (see the module doc of
`WideTransformTest`: not supplied by positivity); (d) `base`; the phase bounds; and the clock
inequalities of the schedule `D`.

Not proved here: the displayed hypotheses. In particular, the restatement of
`OffAxisTop.node_join_contradiction_germ` in this form needs the moment table of the last stage
of the node-join continuation (`rows`), which `ScalarElevenTop.node_join_contradiction11` derives
internally (`NodeSourceChain.pos_observed_iteration`) but does not export; and the window and the
degree of that stage as programs of the datum `(T(x), x)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideTransformTop

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open FinitePolePilotBox (phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotIteration (rows_window_congr)
open FinitePolePilotTail (positive_terms_mono)
open FinitePolePilotTransfer (coefficientRows disk_of_coefficients)
open ActualLaplaceIteration (five_payment)
open OffAxisTest (testLevel germ_test_contradiction)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open WideTransformPair (stepDemand)
open WideTransformChain (pairObservation)
open WideTransformCharts (exitPoint onDatum windowChart)
open WideTransformTest (finalPhase final_phase_at germStageBody germ_test_of_chain)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The phases of the last stage are bounded if the stage-indexed phases are. -/
theorem final_phase_bounds (phases : PTm 2) (Tp : PTm 1) (N X : PTm n)
    (h : Γ ⊢[PRAAx] phaseBounds phases N (pairT (inst1 Tp X) X)) :
    Γ ⊢[PRAAx] phaseBounds (finalPhase phases Tp) N X := by
  refine .allI (.impI ?_)
  rw [final_phase_at]
  simpa only [Syn.shift,subst_pairT,subst_inst1] using h.allOpen.wk.impE Prf.hyp0

/-- **The finite pole contradiction with the chain.** Every formula follows from the data of the
final quadrature and germ, the moment table at `P ≥ 5(d+1)`, and the hypotheses (a)–(d) of
`WideTransformTest.germ_test_of_chain`. -/
theorem chain_contradiction (phases w a : PTm 2) (Nw Dg Aw Tp : PTm 1) (Q Aq : PTm 3) (D : PR 3)
    (X C B P K : PTm n) (φ : Fm PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms w (inst1 Nw X) X) (ha : Γ ⊢[PRAAx] positiveTerms a (inst1 Nw X) X)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (inst1 Dg X))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients C (inst1 Dg X) (succ (inst1 Dg X)))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows w a (inst1 Nw X) (inst1 Dg X) X C P)
    (hP : Γ ⊢[PRAAx] le (num 5*succ (inst1 Dg X)) P)
    (hA : Γ ⊢[PRAAx] le (two*(B+one)) (inst1 Aw X))
    (phasesBound : Γ ⊢[PRAAx] .all (phaseBounds phases (inst1 Nw (Syn.shift X)) (pairT (var 0) (Syn.shift X))))
    (germInputs : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (inst1 Tp X)) ⟶
      germStageBody (windowChart phases w a Nw Dg) Q (onDatum Dg) (onDatum Aw) Aq D (var 0)
        (horizon D (Syn.shift (inst1 Tp X)) (Syn.shift K) (succ (var 0)) (Syn.shift X)) (Syn.shift X)))
    (hQT : Γ ⊢[PRAAx] length (inst3 Q (inst1 Tp X) K X) ≐ succ (inst1 Dg X))
    (capQT : Γ ⊢[PRAAx] diskCap (inst3 Q (inst1 Tp X) K X) (num 3) (num 4) (inst3 Aq (inst1 Tp X) K X) one)
    (final : Γ ⊢[PRAAx] le (stepDemand (inst1 Aw X+inst3 Aq (inst1 Tp X) K X) (inst1 Dg X) zero) K)
    (base : Γ ⊢[PRAAx] pairObservation (windowChart phases w a Nw Dg) Q (onDatum Dg) zero
      (horizon D (inst1 Tp X) K zero X) X)
    (big : Γ ⊢[PRAAx] lower (evaluate (inst3 Q (inst1 Tp X) K X) exitPoint) (testLevel B) one) :
    Γ ⊢[PRAAx] φ := by
  let N := inst1 Nw X
  let d := inst1 Dg X
  have test := germ_test_of_chain phases w a Nw Dg Aw Tp Q Aq D X C B P K hw ha hC hcan germ rows hP hA
    phasesBound germInputs hQT capQT final base big
  have hcT : Γ ⊢[PRAAx] phaseBounds phases N (pairT (inst1 Tp X) X) := by
    simpa only [WideTransformCap.subst_phaseBounds,subst_inst1,subst_pairT,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift] using phasesBound.allE (inst1 Tp X)
  have pay := five_payment (succ d) P hP
  have covered : Γ ⊢[PRAAx] le (N+zero) N := le_congr (add_zero _).eqSymm (.eqRefl _) (le_refl _)
  have initial := disk_of_coefficients w a (N+zero) d X C P hC pay.andE₁
    (rows_window_congr w a d X C P (add_zero N).eqSymm rows)
  exact germ_test_contradiction (finalPhase phases Tp) w a N zero d X C B (monus P (succ d)) _ exitPoint φ
    (positive_terms_mono w (N+zero) N X covered hw) (positive_terms_mono a (N+zero) N X covered ha)
    hC hcan germ initial pay.andE₂ (final_phase_bounds phases Tp N X hcT) test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideTransformTop
