import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootWrappedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWaveRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWindow
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPeriodizationTail

/-! The shifted Jacobi window has a uniform cutoff tail at both signed
indices. The phase contributes its finite uniform bound and the Gaussian factor
uses the checked reciprocal-square decay. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (euclidean)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianFourierPeriodizationTail (node_decay)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product_one_right bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn scaled_tail_bound_on)
open MetricTactics (bounded_sum_same)
open QSumTactics (qsum_split_of_eq)
open TerminalVacuumJacobiIndex (mode paired)
open TerminalVacuumJacobiSummand (sample phaseOrder phaseIndex wave order_positive)
open TerminalVacuumJacobiWaveRange (lower_argument)
open TerminalVacuumJacobiWindow (body body_at data subst_data window)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)
local notation "C" => pw (num 3) (num 8)

/-- Absolute domination at an original shifted row, for either sign. -/
theorem paired_bound (p q N c d j K : PTm n) (a b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hj : Γ ⊢[PRAAx] le two j) (range : Γ ⊢[PRAAx] le j K)
    (hour : Γ ⊢[PRAAx] le (two*c*(K*K)) (unit q)) :
    Γ ⊢[PRAAx] bounded (paired p q N c d a b j) (num 36*d*C) (c*(succ j*succ j)) := by
  let k := pred j
  have jr : Γ ⊢[PRAAx] succ k ≐ j :=
    (Common.pos_of_one_le' j (le_trans Common.one_le_two hj)).eqSymm
  have near := le_congr (.eqRefl two) jr.eqSymm hj
  have hk : Γ ⊢[PRAAx] le one k := by ipra_le sl near
  have hjk : Γ ⊢[PRAAx] le k j := le_congr (.eqRefl k) jr (le_succ_self k)
  have hP := Common.one_le_mul two N Common.one_le_two hN
  have hD := Common.one_le_mul _ _ hc (Common.one_le_mul _ _ hk hk)
  have hO := order_positive N hN
  have atMode (back : Bool) : Γ ⊢[PRAAx] bounded (sample p q N c d a b (mode back N b j))
      (two*d*C) (c*(k*k)) := by
    have abs := node_decay q (zabs (wave N b (mode back N b j))) (two*N) c d k K
      hP hc hd hk (lower_argument back N j b hN hj) (le_trans hjk range) hour
    have r := le_of_lt (euclidean (phaseIndex N a b (mode back N b j)) (phaseOrder N) hO).andE₂
    have phase := root_sample_bounded p (phaseOrder N) _ hO r
    exact bounded_product_one_right hD abs phase
  have localBound := bound_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] two*d*C+two*d*C ≐ num 4*d*C)
    (.eqRefl _) (bounded_sum_same hD (atMode false) (atMode true))
  have read : Γ ⊢[PRAAx] succ j ≐ k+two := (congrSucc jr).eqSymm.eqTrans (by ipra_ring)
  have wide : Γ ⊢[PRAAx] le (succ j) (num 3*k) :=
    le_congr read.eqSymm (.eqRefl _) (by ipra_le 2*sl hk)
  have fits : Γ ⊢[PRAAx] le ((num 4*d*C)*(c*(succ j*succ j))) ((num 36*d*C)*(c*(k*k))) := by
    have h := Common.mul_le_mul wide wide
    ipra_le 4*𝔞 c*𝔞 d*𝔞(C)*sl h
  have hD' := Common.one_le_mul _ _ hc (Common.one_le_mul _ _ (Common.one_le_succ j) (Common.one_le_succ j))
  exact bounded_radius_mono _ _ _ _ _ hD hD' fits localBound

/-- At a fixed paid Gaussian clock, enlarging the cutoff changes the
entire finite torsion window by at most `36 * 3^8 * d / (c*K)`, uniformly in the
period coordinates and all phase observations. -/
theorem cutoff_tail (p q N c d K L : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hK : Γ ⊢[PRAAx] le two K)
    (hour : Γ ⊢[PRAAx] le (two*c*((K+L)*(K+L))) (unit q)) :
    Γ ⊢[PRAAx] distanceBounded (window p q N c d (K+L) a b) (window p q N c d K a b)
      (num 36*d*C) (c*K) := by
  let x := data p q N c d a b
  have rows : Γ ⊢[PRAAx] scaledRowsBoundedOn (offB body) K L (num 36*d*C) c (pairT K x) := by
    unfold scaledRowsBoundedOn
    ipra_enter [hi] with [hN,hc,hd,hK,hour] using [x,subst_data,unit,pw,subst_ap2]
    ipra_scope i sh Δ
    let k := sh K+i
    let w := fun (r : ZT n) => r.subst (fun j => var j.succ)
    let x' := data (sh p) (sh q) (sh N) (sh c) (sh d) (w a) (w b)
    have read := (inst2_offB_pair (Γ := Δ) body i (sh K) x').eqTrans
      (body_at (sh p) (sh q) (sh N) (sh c) (sh d) k (w a) (w b))
    have rowBound := paired_bound (sh p) (sh q) (sh N) (sh c) (sh d) k (sh K+sh L) (w a) (w b)
      hN hc hd (le_trans hK (le_add_right _ _)) (add_le_add_left _ (le_of_lt hi)) hour
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) rowBound
  have tail := scaled_tail_bound_on (offB body) K L (num 36*d*C) c (pairT K x)
    (le_trans Common.one_le_two hK) hc rows
  have split := qsum_split_of_eq body (Γ := Γ) (x := x) (.eqRefl (K+L))
  have suffix := sum_canonical (Γ := Γ) (offB body) L (pairT K x)
  have e := (qsub_congr split (.eqRefl _)).eqTrans (qadd_sub_cancel (sum body K x) (sum (offB body) L (pairT K x)) suffix)
  exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) tail

#print axioms paired_bound
#print axioms cutoff_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiTail
