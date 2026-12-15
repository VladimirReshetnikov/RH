import IPRADerivations.Algebra.DividedPowers.SepticThreeInverse
import IPRADerivations.Algebra.FiniteSeries.MapRescaledSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeFixedSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridExtension

/-! # The inert curve and its inverse change of scale in the quartic extension -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse frameInverse)
open Coefficients
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeBaseCurve (k S d : PTm n) :=
  let p : PTm n := num 3
  let q := pw p k
  let D := inertDegree p
  let u := pred q * primePowerInverse p k two
  let R := weightedRoot q p u
  let X := MonicBasis.basis q D one
  let j := primePowerInverse p k (num 32)
  let a := septicThreeCoefficient q D R S X j k
  let K := septicThreeRadical q D R S j k
  let V := septicThreeWeight q D R S K k
  curveSeries p k D R S X d a V

def threeGridCurve (k S s t d : PTm n) :=
  let p : PTm n := num 3
  let q := pw p k
  let u := pred q * primePowerInverse p k two
  jetMap quarticEmbedding (succ d) (quarticData q p (inertDegree p) s t u) (threeBaseCurve k S d)

theorem three_grid_curve (k S s t d : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let p : PTm n := num 3
    let q := pw p k
    let D := inertDegree p
    let F := two*(two*D)
    let u := pred q * primePowerInverse p k two
    let R := weightedRoot q p u
    let T := quarticRelation q p D s u
    let X := quarticParameter q p D s t u
    let x := quarticData q p D s t u
    let z := inst2 quarticEmbedding (septicThreeFourth q D R S (primePowerInverse p k (num 32)) k) x
    let w := inst2 quarticEmbedding (septicThreeInverse k D R S) x
    let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
    Γ ⊢[PRAAx] coeffMul q F T t w z ≐ coeffUnit q F T t ⋏
      jetRescale q F T t (succ d) z (threeGridCurve k S s t d) ≐ scaledRationalSeries p k F T t X d Y := by
  intro p q D F u R T X x z w Y
  obtain ⟨hq,_⟩ := three_trace_inputs k s t hk
  have hD : Γ ⊢[PRAAx] le two D := inert_three_width
  have pos := le_trans Common.one_le_two hD
  have hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) pos
  have maps := quartic_split_linear q p D S s t u hq hD
  have hom := maps.andE₁.andE₂.andE₂.andE₁
  refine .andI (coeff_map_inverse _ _ _ _ _ _ _ _ _ _ _ _ hom (septic_three_inverse k D R S hk pos hR)) ?_
  exact map_rescaled_series quarticEmbedding scaledRationalBody q D R S q F T t x
    (MonicBasis.basis q D one) X (succ d) (pairT (pairT p k) Y) _ _
    hom maps.andE₂.andE₂ (quartic_generator q p D s t u hq hD) (three_fixed_series k S d hk)

#print axioms three_grid_curve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
