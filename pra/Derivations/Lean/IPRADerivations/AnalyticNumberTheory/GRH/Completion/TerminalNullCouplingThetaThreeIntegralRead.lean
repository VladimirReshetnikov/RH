import IPRADerivations.Algebra.FiniteSeries.RationalWordDilation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeWordRead

/-! # Prescribing a rational prefactor integral at three

Construct the source table from the rational values indexed by exponent
words. Only the substituted row product still needs a comparison. -/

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
open ModularArithmetic (primePowerInverse)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)

variable {Γ : List (Fm PTm 1)}

theorem three_integral_read (v : FamilyNetwork 1) (H c b S d u M e j A B : PTm 1)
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
    let C := integralWordTable p k D R S X d L A
    let P := commonSource U v H c b D d R S (threeSourceTable S d L C) u (var 0)
    let i := LeanProofs.IPRA.Algebra.FiniteSeries.wordIndex d L e d
    let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
    let Q := formProduct l q D R S d L (b*v.m*H) (var 0) (scaledRationalSeries p k D R S X d Y)
    (Γ ⊢[PRAAx] coefficients p A (Algebra.FiniteSeries.wordBlock d L)) →
    (Γ ⊢[PRAAx] scaledWords p k D R S X d L B Q) →
    (Γ ⊢[PRAAx] scaledEntry p k D R S X d
      (threeWordRead d L (rationalWordTable d L A) B c u e j) (entry P i)) := by
  intro k L p q D R X y a K V l U C P i Y Q ha hb
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  exact three_word_read v H c b S d C u M e j (rationalWordTable d L A) B atThree hd w degree hr
    (integral_word_dilation p k D R S X d L A hp ha) hb

#print axioms three_integral_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
