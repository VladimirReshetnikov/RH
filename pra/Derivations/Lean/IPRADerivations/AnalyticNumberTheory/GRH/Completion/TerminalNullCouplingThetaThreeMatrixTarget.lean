import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeIntegralRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeTarget

/-! # Matrix read and full-precision integrality for a rational target at three

The rational value can be identified with a proposed global coefficient
inside iPRA. Its two required conclusions then hold for that coefficient. -/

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
open HeckeColengthResidueSums (scalarVector)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)

variable {Γ : List (Fm PTm 1)}

theorem three_matrix_target (v : FamilyNetwork 1) (H c b S d u M e j A B G : PTm 1)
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
    let T := scalarVector q D (pred q) (actionScalar q D R S two)
    let value := threeWordRead d L (rationalWordTable d L A) B c u e j
    (Γ ⊢[PRAAx] coefficients p A (Algebra.FiniteSeries.wordBlock d L)) →
    (Γ ⊢[PRAAx] scaledWords p k D R S X d L B Q) →
    (Γ ⊢[PRAAx] G ≐ value) →
    (Γ ⊢[PRAAx] integral p (multiply (natCode q) G) ⋏
      monicMul q D R S (degreeFactor q D R S X T D d) (entry P i) ≐ target p d D R S G) := by
  intro k L p q D R X y a K V l U C P i Y Q T value ha hb eq
  apply three_scaled_target d S G (entry P i) hd
  exact scaled_entry_congr eq (.eqRefl _) (three_integral_read v H c b S d u M e j A B atThree hd w degree hr ha hb)

#print axioms three_matrix_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
