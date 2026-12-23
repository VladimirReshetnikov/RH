import IPRADerivations.Algebra.FiniteSeries.TowerWordTrace
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ExponentialScaleUnits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalLocalLog

/-! # A weighted multiplication trace as the common projection

The same trace weight must work for the entire degree. Neither the
coordinates of the unprojected coefficients nor the unramified
degree need to be units. Only the ramification degree divides the
trace in the comparison with the rational coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (towerWordTraceMultiplier tower_word_trace)
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients (monicMultiplicationTrace)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalArithmetic (multiply)
open RationalPrimeDivisibility (agreesAt agree_congr)
open Primes (prime)
open TerminalNullFrame (FamilyNetwork polynomial)
open TerminalNullFrame.MinorSubst (degreeWord volume)
open TerminalNullFrame.LiftSubst (double_precision monicMul)
open TerminalNullFrame.LiftSubst.Theta

variable {M : PRAModel} {x : M.V}

def frameTraceRead (a : FamilyNetwork 1) (b d D c u H k Cr r h B j y : PTm 1) :=
  let F := D*c
  let N := succ (succ F)
  let U := towerScalarUnit a d F u
  let V := towerScalarUnit a d F (ModularArithmetic.primePowerInverse a.p (d+d) u)
  let f := fieldSequence a.p c N
  let R := towerRelation a d F N f D U
  let X := towerParameter a d F N f D c zero U
  let q := pw a.p (d+d)
  let Y := monicMul q F R zero (degreeFactor q F R zero X V D d) (frameEntry a b d D c u H k Cr r h j)
  let z := natCode (pw a.p d)
  agreesAt a.p (d+d) (multiply z (multiply (multiply z y) (natCode D)))
    (natCode (monicMultiplicationTrace q F R zero (monicMul q F R zero B Y)))

theorem projected_of_trace (s : CurveBranch) (a : FamilyNetwork 1)
    (b d c u H k Cr r h B : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (odd : (rem a.p two ≐ one) ∈ theory M x)
    (hd : le one d ∈ theory M x) (hc : le one c ∈ theory M x) :
    let D := s.denominator a.p
    (∀ j : PTm 1, degreeWord d (volume a.Q b a.m) j d ∈ theory M x →
      frameTraceRead a b d D c u H k Cr r h B j (inst2 G j (var 0)) ∈ theory M x) →
    projectedWords (theory M x) a b d D c u H k Cr r h G := by
  intro D rows
  let F := D*c
  let N := succ (succ F)
  let f := fieldSequence a.p c N
  let q := pw a.p (d+d)
  let R := towerRelation a d F N f D (towerScalarUnit a d F u)
  have hD : le two D ∈ theory M x := by
    ipra_derive [hp]
    cases s with
    | inert => exact ExponentialScales.inert_degree _ hp.andE₁
    | ramified => exact ExponentialScales.ramified_degree _ hp.andE₁
  have hF : le two F ∈ theory M x := by
    ipra_derive [hD,hc]
    exact le_congr (Common.mul_one_right _) (.eqRefl _) (Common.mul_le_mul hD hc)
  refine ⟨towerWordTraceMultiplier q F R zero D c f B,pred F,D,?_,?_,?_,?_⟩
  · ipra_derive [hF]
    exact Common.pred_lt (Common.pos_of_one_le (le_trans Common.one_le_two hF))
  · exact ipra_fact [hD] => le_trans Common.one_le_two hD
  · ipra_derive [hp,odd]
    cases s with
    | inert => exact ExponentialScales.inert_unit hp
    | ramified => exact ExponentialScales.ramified_unit hp odd
  intro j word
  ipra_derive [hp,hd,hD,hF,row := rows j word]
  have hq := (double_precision a.p d hp hd).andE₁
  refine agree_congr (.eqRefl _) (natCode_congr ?_) row
  exact (tower_word_trace q F N a.p c (polynomial a.p c) D zero u B _ hq hF (.eqRefl _)
    (le_refl N) (le_trans Common.one_le_two hD)).eqSymm

#print axioms projected_of_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute
