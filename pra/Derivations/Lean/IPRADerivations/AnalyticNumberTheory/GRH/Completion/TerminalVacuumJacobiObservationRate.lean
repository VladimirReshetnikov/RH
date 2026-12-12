import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiLatticeRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWindow
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Core.LogicTactics

/-! The finite Jacobi window is cofinal in both observation clocks.
The pointwise rate uses the actual original Gaussian and phase
programs at every occupied signed mode. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiObservationRate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor productBudget rootSample_precision_distance)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianEulerIntegrandName (decayF decayData decayPoint)
open GaussianExponentialReference (unit_monotone)
open GaussianFourierMomentCommonGrid (weight)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNameArithmetic (product_distance)
open GaussianNameEquivalence (point_at)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_two_errors)
open GaussianRationalMetric (distanceBounded)
open QSumTactics (qsum_distance_add_same)
open TerminalVacuumJacobiIndex (mode paired)
open TerminalVacuumJacobiLatticeRows (weight_bound)
open TerminalVacuumJacobiSummand (wave phaseOrder phaseIndex sample order_positive)
open TerminalVacuumJacobiWindow (window body_at subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Pcap" => pw (num 3) (num 8)

def sampleBudget : PTm n := two*Pcap+num 3*productBudget
def rowBudget : PTm n := sampleBudget+sampleBudget
ipra_subst sampleBudget [productBudget,pw]
ipra_subst rowBudget

private theorem weight_close (q q' t A D c d : PTm n)
    (hq : Γ ⊢[PRAAx] le t q) (hq' : Γ ⊢[PRAAx] le t q') :
    Γ ⊢[PRAAx] distanceBounded (weight q A D c d) (weight q' A D c d) two (unit t) := by
  let B := d*(D*D)
  let H := decayPoint (c*(A*A)) B
  have regular := GaussianRadiusExponentialName.name_regular (Γ := Γ) constantF _ H
    (GaussianGammaFiniteApproximantName.exponential_input constantF H (constant_regular _))
  exact distance_two_errors _ _ _ _ _ (unit_positive q) (unit_positive q') (unit_positive t)
    (unit_monotone hq) (unit_monotone hq')
    (point_at decayF (decayData (c*(A*A)) B) q q' regular)

private theorem phase_close (p p' O r t : PTm n)
    (hO : Γ ⊢[PRAAx] le one O) (hr : Γ ⊢[PRAAx] le r O)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hp' : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p') :
    Γ ⊢[PRAAx] distanceBounded (rootSample p O r) (rootSample p' O r) productBudget (unit t) :=
  .orE (le_total p p')
    (distance_symmetric _ _ _ _ (unit_positive t) (rootSample_precision_distance p p' O r t hO.wk hr.wk hp.wk Prf.hyp0))
    (rootSample_precision_distance p' p O r t hO.wk hr.wk hp'.wk Prf.hyp0)

/-- Arbitrarily ordered and independently refined native clocks
preserve each literal shifted sample with an explicit common rate. -/
theorem sample_close (p p' q q' N c d t : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hp' : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p')
    (hq : Γ ⊢[PRAAx] le t q) (hq' : Γ ⊢[PRAAx] le t q') :
    Γ ⊢[PRAAx] distanceBounded (sample p q N c d a b i) (sample p' q' N c d a b i) sampleBudget (unit t) := by
  let O := phaseOrder N
  let r := remainder (phaseIndex N a b i) O
  let A := zabs (wave N b i)
  have hO := order_positive N hN
  have hr : Γ ⊢[PRAAx] le r O := le_of_lt (remainder_range _ _ hO)
  have z := phase_close p p' O r t hO hr hp hp'
  have w := weight_close q q' t A (two*N) c d hq hq'
  exact product_distance _ _ _ _ _ _ _ _ _ (unit_positive t) w z
    (root_sample_bounded p O r hO hr)
    (weight_bound q' A (two*N) c d (Common.one_le_mul _ _ Common.one_le_two hN) hd)

/-- The literal finite paired sum at one cutoff has error proportional
to the number of rows and the worse paid observation precision. -/
theorem window_close (p p' q q' N c d K t : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hp' : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p')
    (hq : Γ ⊢[PRAAx] le t q) (hq' : Γ ⊢[PRAAx] le t q') :
    Γ ⊢[PRAAx] distanceBounded (window p q N c d K a b) (window p' q' N c d K a b)
      (K*rowBudget) (unit t) := by
  ipra_qsum_dist rowBudget (unit t) [_hj] with [hN,hd,hp,hp',hq,hq'] using
    [window,subst_data,subst_rowBudget,subst_unit,subst_phasePrecisionFloor]
  ipra_scope j sh Δ
  let w := fun (r : ZT n) => r.subst (fun i => var i.succ)
  have termAt (back : Bool) := sample_close (sh p) (sh p') (sh q) (sh q') (sh N) (sh c) (sh d) (sh t)
    (w a) (w b) (mode back (sh N) (w b) j) hN hd hp hp' hq hq'
  have row := qsum_distance_add_same (unit_positive (sh t)) (termAt false) (termAt true)
  exact distance_congr (body_at (sh p) (sh q) (sh N) (sh c) (sh d) j (w a) (w b)).eqSymm
    (body_at (sh p') (sh q') (sh N) (sh c) (sh d) j (w a) (w b)).eqSymm (.eqRefl _) (.eqRefl _) row

#print axioms sample_close
#print axioms window_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiObservationRate
