import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeWeightedGrid

/-! # Normalized rational sample expansions at three

Use the common denominator (h²)^r of an inversion formula. It is
enough that h is positive and prime to three. At degree zero the
sample values alone suffice. At positive degrees the same unnormalized
weights must work for every word in the slice. The input to the
sample program may depend on the word. -/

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
open RationalDeterminantPrimeIntegral (integral integralTerms)
open RationalNaturalFractions (unitWeight)
open RationalPolynomialPrimeIntegral (coefficients)
open RationalGaussianEmbedding (scalarZero)
open RationalConvolutionLinear (integralFamily)

variable {M : PRAModel} {x : M.V}

theorem three_source_of_average_grid (v : FamilyNetwork 1) (b d h r : PTm 1) (G : PTm 2) :
    let Ω := theory M x
    let p : PTm 1 := num 3
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let word := fun e => degreeWord d L e d ∈ Ω
    let y := fun e => inst2 G e (var 0)
    let N := pw (h*h) r
    le one h ∈ Ω → neg (dvd p h) ∈ Ω →
    ((d ≐ zero) ∈ Ω → ∃ (g : PTm 2) (T u : PTm 1),
      (y zero ≐ unitWeight (RationalFiniteSum.sum g T u) N) ∈ Ω ∧ integralTerms g p u T ∈ Ω) →
    (le one d ∈ Ω → (∃ e, word e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ (f g : PTm 2) (W A T j : PTm 1),
        (d ≐ num 4*j) ∈ Ω ∧ coefficients p W T ∈ Ω ∧
        integralFamily f p A T (Algebra.FiniteSeries.wordBlock d L) ∈ Ω ∧
        ∀ e, word e →
          ∃ u : PTm 1,
          (y e ≐ unitWeight (RationalFiniteSum.sum g T u) N) ∈ Ω ∧
          wordPowerTerms f g d L W A T (threeGridTable v b d) (num 5) e d (pw (num 28) j) u ∈ Ω) →
    threeSource v Ω b d G := by
  intro Ω p z L word y N hh unit constant grid
  have hp : ([] : List (Fm PTm 1)) ⊢[PRAAx] Primes.prime p :=
    prime_num 3 1 (by decide) (by decide) (by decide)
  refine three_source_of_live_grid v b d G ?_ ?_
  · exact fun hd => integral_slice_average (maximal M x) p h r _ hp hh unit (constant hd)
  exact fun hd => live_slice_of_average (maximal M x) p d L (threeGridTable v b d)
    (num 5) (num 4) (num 28) h r y hp hh unit (grid hd)

#print axioms three_source_of_average_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
