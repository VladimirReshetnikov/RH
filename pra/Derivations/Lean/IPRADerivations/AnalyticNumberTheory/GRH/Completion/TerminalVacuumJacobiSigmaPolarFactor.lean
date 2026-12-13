import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPolar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaRadialAdd

/-! Polarization for the actual Gaussian names, with each
square formed by the ordinary product program. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPolarFactor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiHermitianBasis (normNumerator exponentDenominator denominator_positive)
open TerminalVacuumJacobiHermitianSection (factorData factor_name)
open TerminalVacuumJacobiSigmaPolar (parallelogram)
open TerminalVacuumJacobiSigmaRadialAdd (radial_add)
open TerminalVacuumJacobiTransitionName (radialData radial_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev pairF := multiplyF tF tF
def pairData (N d : PTm n) (a b r s : ZT n) :=
  multiplyData tF tF (factorData N d a b) (factorData N d r s)

theorem factors (N d : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent pairF (multiplyF pairF pairF)
      (pairData N d (a+r) (b+s) (a-r) (b-s))
      (multiplyData pairF pairF (pairData N d a b a b) (pairData N d r s r s)) := by
  let R := exponentDenominator d N
  let A := normNumerator d a b
  let B := normNumerator d r s
  let X := normNumerator d (a+r) (b+s)
  let Y := normNumerator d (a-r) (b-s)
  have hR := denominator_positive d N hd hN
  have left := radial_add R X Y _ d hR hd (parallelogram d a b r s)
  have right := radial_add R (A+A) (B+B) _ d hR hd (.eqRefl _)
  refine cross_trans _ _ _ _ _ _ left (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ right) ?_)
  have first := radial_add R A A _ d hR hd (.eqRefl _)
  have second := radial_add R B B _ d hR hd (.eqRefl _)
  ipra_name_ring with [first,second,radial_name R A d hR hd,radial_name R B d hR hd,
    radial_name R (A+A) d hR hd,radial_name R (B+B) d hR hd]
    using [pairData,pairF,factorData,A,B,R]

#print axioms factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPolarFactor
