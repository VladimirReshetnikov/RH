import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridMatch

/-! # From row factorizations to the source at three

The only modular input is the factorization of the individual rows.
The required rational value reads a fifth power of the grid table. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.PTm (num)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis
open RationalPolynomialPrimeIntegral (coefficients)
open RationalGaussianEmbedding (scalarZero)
open RationalNaturalFractions (unitWeight)

variable {M : PRAModel} {x : M.V}

theorem three_source_of_factors (g : PTm 2) (v : FamilyNetwork 1) (b d S s t A y j : PTm 1) (G : PTm 2)
    (hd : le one d ∈ theory M x) (factors : threeGridFactors g v b d S s t y ∈ theory M x) :
    let p : PTm 1 := num 3
    let r : PTm 1 := num 5*(one*one)
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let word := fun e => degreeWord d L e d ∈ theory M x
    let raw := fun e => wordPowerRead d L (rationalWordTable d L A) (threeGridTable v b d) r e d
    coefficients p A (Algebra.FiniteSeries.wordBlock d L) ∈ theory M x →
    (∀ e, word e → ((d ≐ num 4*j ⋏ inst2 G e (var 0) ≐ unitWeight (raw e) (pw (num 28) j)) ⋎
      (raw e ≐ scalarZero ⋏ inst2 G e (var 0) ≐ scalarZero)) ∈ theory M x) →
    threeSource v (theory M x) b d G := by
  intro p r z L word raw ha value
  refine three_source_of_expansion v b d S s t A (threeGridWords g v b d S s t A y) r j G hd ?_ ha ?_ value
  · exact close (maximal M x) (by simp [Uses] : Uses (theory M x) [])
      (Common.one_le_mul _ _ (num_le (a := 1) (b := 5) (by decide))
        (Common.one_le_mul _ _ (le_refl one) (le_refl one)))
  intro e w
  have ctx := prepend hd (prepend factors (prepend w (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) ctx (three_grid_factors g v b d S s t A y e (item ctx 0) (item ctx 1) (item ctx 2))

#print axioms three_source_of_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
