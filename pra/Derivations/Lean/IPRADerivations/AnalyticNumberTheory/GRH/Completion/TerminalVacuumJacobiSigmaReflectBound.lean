import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaReflectWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaReflectQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiTail

/-! Reflection of the original finite Jacobi window. The lone unpaired
endpoint at each address costs just one Gaussian estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (euclidean)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit)
open GaussianFourierPeriodizationTail (node_decay)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bounded_product_one_right bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr)
open MetricTactics (bounded_difference_same)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiSummand (sample phaseOrder phaseIndex wave order_positive)
open TerminalVacuumJacobiWaveRange (lower_argument)
open TerminalVacuumJacobiWindow (window)
open TerminalVacuumJacobiSigmaReflectWindow (reflect_at reflect_off)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "C" => pw (num 3) (num 8)

private theorem cancel (x y u v : PTm n)
    (e : Γ ⊢[PRAAx] qadd x u ≐ qadd y v) :
    Γ ⊢[PRAAx] qsub x y ≐ qsub v u := by
  ipra_gauss_eq with [e]

private theorem estimate (x y u v d D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (e : Γ ⊢[PRAAx] qadd x u ≐ qadd y v)
    (hu : Γ ⊢[PRAAx] bounded u (two*d*C) D)
    (hv : Γ ⊢[PRAAx] bounded v (two*d*C) D) :
    Γ ⊢[PRAAx] distanceBounded x y (num 4*d*C) D :=
  bound_congr (cancel x y u v e).eqSymm (by ipra_ring) (.eqRefl _)
    (bounded_difference_same hD hv hu)

theorem reflection_distance (p q N c d K : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hK : Γ ⊢[PRAAx] le two K) (hour : Γ ⊢[PRAAx] le (two*c*(K*K)) (unit q)) :
    Γ ⊢[PRAAx] distanceBounded (window p q N c d K a b) (window p q N c d K (-a) (-b))
      (num 4*d*C) (c*(pred K*pred K)) := by
  let k := pred K
  have jr : Γ ⊢[PRAAx] succ k ≐ K :=
    (Common.pos_of_one_le' K (le_trans Common.one_le_two hK)).eqSymm
  have near := le_congr (.eqRefl two) jr.eqSymm hK
  have hk : Γ ⊢[PRAAx] le one k := by ipra_le sl near
  have hjk : Γ ⊢[PRAAx] le k K := le_congr (.eqRefl k) jr (le_succ_self k)
  have hP := Common.one_le_mul two N Common.one_le_two hN
  have hD := Common.one_le_mul _ _ hc (Common.one_le_mul _ _ hk hk)
  have hO := order_positive N hN
  have endpoint (x y : ZT n) : Γ ⊢[PRAAx] bounded (sample p q N c d x y (mode true N y K))
      (two*d*C) (c*(k*k)) := by
    have abs := node_decay q (zabs (wave N y (mode true N y K))) (two*N) c d k K
      hP hc hd hk (lower_argument true N K y hN hK) hjk hour
    have r := le_of_lt (euclidean (phaseIndex N x y (mode true N y K)) (phaseOrder N) hO).andE₂
    have phase := root_sample_bounded p (phaseOrder N) _ hO r
    exact bounded_product_one_right hD abs phase
  apply Prf.orE (TerminalVacuumJacobiSigmaReflectQuotient.split N b hN)
  · exact estimate _ _ _ _ _ _ hD.wk
      (qadd_congr (reflect_at p q N c d K a b hN.wk Prf.hyp0) (.eqRefl _))
      (endpoint a b).wk (endpoint a b).wk
  · exact estimate _ _ _ _ _ _ hD.wk (reflect_off p q N c d K a b hN.wk Prf.hyp0)
      (endpoint a b).wk (endpoint (-a) (-b)).wk

#print axioms reflection_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectBound
