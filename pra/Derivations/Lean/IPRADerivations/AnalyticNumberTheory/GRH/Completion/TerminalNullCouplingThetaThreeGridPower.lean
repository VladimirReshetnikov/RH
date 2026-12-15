import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridTable
import IPRADerivations.Algebra.FiniteSeries.RationalRootWordRead
import IPRADerivations.Algebra.FiniteSeries.RationalWordDilation

/-! # Read any power of the period-five grid with an integral prefactor

The Fourier weights are evaluated in the extension, while the rational
coefficient uses only the trace table. Both the exponent and the
requested degree can be chosen after forming this table. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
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
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem three_grid_power (v : FamilyNetwork n) (b d s t A r e j : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le one r)
    (w : Γ ⊢[PRAAx] degreeWord d (volume (threeNetwork v).Q b (threeNetwork v).m) e j)
    (hj : Γ ⊢[PRAAx] le j d) :
    let p : PTm n := num 3
    let H : PTm n := num 5
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let F := two*(two*D)
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let K := ReducedResidues.labels H
    let u := pred q * primePowerInverse p k two
    let T := quarticRelation q p D s u
    let X := quarticParameter q p D s t u
    let Z := quarticFifth q p D k s t
    let M := fourierForms q F T t Z H z.Q b z.m K (frameInverse p H one)
    let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
    let E := scaledRationalSeries p k F T t X d Y
    let B := matrixProduct q F T t d L ((b*z.m)*H) M E
    let C := integralWordTable p k F T t X d L A
    let W := wordDilation q F d L p (wordTable d L q F C)
    let N := wordLength d L
    let P := jetMul q F T t N W (jetPower q F T t N B r)
    let value := wordPowerRead d L (rationalWordTable d L A) (threeGridTable v b d) r e j
    (Γ ⊢[PRAAx] coefficients p A (Algebra.FiniteSeries.wordBlock d L)) →
    (Γ ⊢[PRAAx] scaledEntry p k F T t X j value
      (entry P (Algebra.FiniteSeries.wordIndex d L e j))) := by
  intro p H k q D F z L K u T X Z M Y E B C W N P value ha
  have hp : Γ ⊢[PRAAx] Primes.prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  obtain ⟨hq,hF,hT,_⟩ := three_trace_inputs k s t (le_trans hd (le_add_left d d))
  exact scaled_word_power_read p k F T t X d L _ _ W B r e j hp hq hF hT
    (integral_word_dilation _ _ _ _ _ _ _ _ _ hp ha)
    (three_grid_rational_words v b d s t hd) hr w hj

#print axioms three_grid_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
