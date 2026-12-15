import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeRationalSource
import IPRADerivations.Algebra.FiniteSeries.RationalWordSliceAverage

/-! # A weighted family of rational products at three

The weights and prefactors are chosen once per degree. Each term of
the given sum may use its own prefactor but the fifth power and the
denominator are shared. The family length is internal to the model. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open TerminalModelGuard (theory maximal)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis
open RationalDeterminantPrimeIntegral (integral)
open RationalPolynomialPrimeIntegral (coefficients)
open RationalGaussianEmbedding (scalarZero)
open RationalConvolutionLinear (integralFamily)

variable {M : PRAModel} {x : M.V}

theorem three_source_of_weighted_grid (v : FamilyNetwork 1) (b d : PTm 1) (G : PTm 2) :
    let Ω := theory M x
    let p : PTm 1 := num 3
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let word := fun e => degreeWord d L e d ∈ Ω
    let y := fun e => inst2 G e (var 0)
    ((d ≐ zero) ∈ Ω → integral p (y zero) ∈ Ω) →
    (le one d ∈ Ω → (∃ e, word e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ (f g : PTm 2) (W A T j : PTm 1),
        (d ≐ num 4*j) ∈ Ω ∧ coefficients p W T ∈ Ω ∧
        integralFamily f p A T (Algebra.FiniteSeries.wordBlock d L) ∈ Ω ∧
        ∀ e, word e →
          let u := pairT e (var 0)
          (y e ≐ RationalFiniteSum.sum g T u) ∈ Ω ∧
          wordPowerTerms f g d L W A T (threeGridTable v b d) (num 5) e d (pw (num 28) j) u ∈ Ω) →
    threeSource v Ω b d G := by
  intro Ω p z L word y constant grid
  refine three_source_of_live_grid v b d G constant (fun hd => ?_)
  refine live_slice_of_weighted (maximal M x) p d L (threeGridTable v b d) (num 5) (num 4)
    (num 28) y (prime_num 3 1 (by decide) (by decide) (by decide)) ?_
  intro live
  obtain ⟨f,g,W,A,T,j,deg,hw,ha,read⟩ := grid hd live
  exact ⟨f,g,W,A,T,j,deg,hw,ha,fun e w => ⟨pairT e (var 0),read e w⟩⟩

#print axioms three_source_of_weighted_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
