import IPRADerivations.Algebra.FiniteSeries.RationalRootWordRead
import IPRADerivations.Algebra.FiniteSeries.RationalRootDivision
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeMatrixResidual

/-! # A rational read for the rescaled matrix entry at three

The two input comparisons concern only the prefactor and the product
of the substituted series. The exponent and the chosen word can vary
after those comparisons have been made. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.PTm (num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse prime_not_dvd_power)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le prime_num not_dvd_num)
open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalNaturalFractions (unitWeight)

variable {Γ : List (Fm PTm 1)}

def threeWordRead (d L A B c u e j : PTm 1) :=
  unitWeight (wordPowerRead d L A B (c*(u*u)) e d) (pw (num 28) j)

theorem three_word_read (v : FamilyNetwork 1) (H c b S d C u M e j A B : PTm 1)
    (atThree : v.p = num 3) (hd : Γ ⊢[PRAAx] le one d)
    (w : Γ ⊢[PRAAx] degreeWord d (volume v.Q b v.m) e d)
    (degree : Γ ⊢[PRAAx] d ≐ num 4*j) (hr : Γ ⊢[PRAAx] le one (c*(u*u))) :
    let k := d+d
    let L := volume v.Q b v.m
    let p : PTm 1 := num 3
    let q := pw p k
    let D := inertDegree p
    let R := weightedRoot q p (pred q * primePowerInverse p k two)
    let X := MonicBasis.basis q D one
    let y := primePowerInverse p k (num 32)
    let a := septicThreeCoefficient q D R S X y k
    let K := septicThreeRadical q D R S y k
    let V := septicThreeWeight q D R S K k
    let l := matrixProgram q D R S d L M
    let U := curveProgram l p k D R S X d L a V (var 0)
    let P := commonSource U v H c b D d R S (threeSourceTable S d L C) u (var 0)
    let i := LeanProofs.IPRA.Algebra.FiniteSeries.wordIndex d L e d
    let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
    let Q := formProduct l q D R S d L (b*v.m*H) (var 0) (scaledRationalSeries p k D R S X d Y)
    let W := wordDilation q D d L p (wordTable d L q D C)
    (Γ ⊢[PRAAx] scaledWords p k D R S X d L A W) →
    (Γ ⊢[PRAAx] scaledWords p k D R S X d L B Q) →
    (Γ ⊢[PRAAx] scaledEntry p k D R S X d (threeWordRead d L A B c u e j) (entry P i)) := by
  intro k L p q D R X y a K V l U P i Y Q W ha hb
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hk : Γ ⊢[PRAAx] le one k := le_trans hd (le_add_left d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hD := le_trans Common.one_le_two (inert_three_width (Γ := Γ) (n := 1))
  have hR := weighted_root_lt q p D (pred q * primePowerInverse p k two) (le_trans Common.one_le_two hq) hD
  have h := scaled_word_power_read p k D R S X d L A B W Q (c*(u*u)) e d hp hq hD hR ha hb hr w (le_refl d)
  have unit := prime_not_dvd_power p (num 28) j hp
    (.impI (not_dvd_num 28 3 (by decide) (by decide) (.eqRefl _) .hyp0))
  refine scaled_entry_congr (.eqRefl _)
    (three_rational_entry v H c b S d C u M e j atThree hd w degree) ?_
  exact scaled_entry_divide _ hp hk (pw_one_le (num_le (a := 1) (b := 28) (by decide)) j) unit h

#print axioms three_word_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
