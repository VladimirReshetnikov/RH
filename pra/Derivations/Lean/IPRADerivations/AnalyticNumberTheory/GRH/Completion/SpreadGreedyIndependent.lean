import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyIndependentBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedSource

/-! # Greedy selection at the ordinary harmonic logarithm

A source block meeting the rank fraction can be smaller than the
width charged by the terminal comparison. Use the same greedy
step count for both the rank conclusion and the full-width bill. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalJoinNearBound (rankFraction base farCutoff)
open TerminalLongFormBudget (rankFactor)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric matTrace)
open RationalMetricTraceInequalities (orthProjector)
open RationalSymmetricFactorization (symmetric positivePivots)
open TerminalJoinNearBound (baseLogNum baseLogDen translateCount)
open RationalIndependentColumns (greedy_independent original_budget inside isometries secondMoment)
open RationalGreedySubspaceSelection (greedyRank greedyBasis greedy199Param translateBlockBody)
open RootFreeGreedyRank (greedyStepCount199)
open RationalDivision (rationalEq_of_eq)
open GammaEulerMesh (factorial_positive)
open SpreadWeightLogNear (far_cutoff_guards near_log_enough)
open SpreadWeightLogLevel (weight_base_size)
open GeometricSequenceDecay (one_le_rank)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (n t M : PTm 1)

theorem numerical_bounds
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n) :
    let b := base S n t
    let K := rankFactor (farCutoff S n t) b
    Γ ⊢[PRAAx] le (num 1000) b ⋏ le one K ⋏ le (K+one) (pw b two) := by
  intro b K
  ipra_rcases far_cutoff_guards S n t srcF srcG large as ⟨hN,hQ,fit⟩
  have room := SpreadRamifiedBudget.room _ _ hQ hN fit
  have hb := at_base S n t srcF srcG large
  have big : Γ ⊢[PRAAx] le (num 1000) b := by
    refine le_trans ?_ (weight_base_size _ _ hQ hN fit)
    have high : Γ ⊢[PRAAx] le (num 1024) (pw two (num 81)) :=
      le_congr (pw_numeral 2 10) (.eqRefl _) (pw_le_pw_exp Common.one_le_two (by ipra_le!))
    have small := pw_one_le (le_trans Common.one_le_two hN) (num 40)
    exact le_congr (Common.mul_one_right _) (.eqRefl _)
      (Common.mul_le_mul (le_trans (by ipra_le!) high) small)
  have pos : Γ ⊢[PRAAx] le one K := by
    unfold K rankFactor
    ipra_pos with [hN,hb]
  refine .andI big (.andI pos ?_)
  have size : Γ ⊢[PRAAx] le (num 80*(K+one)+num 3) (num 3*(num 8*b*b)) := room
  ipra_rw [Common.pw_two]
  apply Common.mul_cancel_le (by ipra_le! : Γ ⊢[PRAAx] le one (num 80))
  ipra_le sl size + 56 * 𝔞 b * 𝔞 b + 3

theorem select_independent (U : PTm 2) (G P A N L s d v y : PTm 1)
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (sym : Γ ⊢[PRAAx] symmetric G L) (piv : Γ ⊢[PRAAx] positivePivots G L)
    (pr : Γ ⊢[PRAAx] orthProjector G P L)
    (tr : Γ ⊢[PRAAx] matTrace P L ≐ natCode v)
    (pos : Γ ⊢[PRAAx] positivePivots (metricGram G A L s) s)
    (hd : Γ ⊢[PRAAx] le one d)
    (rank : Γ ⊢[PRAAx] rankFraction S n t s d)
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N L y)
    (sub : Γ ⊢[PRAAx] inside U P A N L s y)
    (moment : Γ ⊢[PRAAx] secondMoment U G A N L s v (base S n t) y) :
    let p := greedy199Param G (metricGram G A L s) A L s y
    let j := greedyStepCount199 v s (baseLogNum S n t M) (baseLogDen S n t M)
    let q := greedyRank (translateBlockBody U) G N L s p j
    let W := greedyBasis (translateBlockBody U) G N L s p j
    Γ ⊢[PRAAx] rankFraction S n t q v ⋏ translateCount S n t M j d v ⋏
      le one q ⋏ le q v ⋏ positivePivots (metricGram G W L q) q ⋏ matEq (matMul P W L L q) W L q := by
  intro p j q W
  let K := rankFactor (farCutoff S n t) (base S n t)
  let B := baseLogNum S n t M
  let D := baseLogDen S n t M
  ipra_rcases numerical_bounds S n t srcF srcG large as ⟨hb,hk,size⟩
  have hD : Γ ⊢[PRAAx] le one D := factorial_positive _
  have bill := original_budget K d s v B D hk hd hD rank
  have sel := greedy_independent U G P A N L s v _ (K+one) B D y sym piv pr (rationalEq_of_eq tr)
    pos hN iso sub hb bill.andE₁ (le_add_left one K) size hD
    (near_log_enough S n t M srcF srcG large hM) moment
  have frac := le_congr (congrMul (add_monus K one) (.eqRefl v)) (.eqRefl _) sel.andE₁
  have hv := le_trans bill.andE₁
    (RationalIndependentColumns.translated_dimension U G P A N L s v y sym piv pr
      (rationalEq_of_eq tr) pos hN iso sub)
  have data := RationalIndependentColumns.translated_basis U G P A N L s v y j sym piv pr tr hN sub
  exact .andI frac (.andI bill.andE₂ (.andI (one_le_rank _ _ _ _ hk hv frac) data))

#print axioms numerical_bounds
#print axioms select_independent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
