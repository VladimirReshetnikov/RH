import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeProductReplay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantGramModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageSource

/-! # From lifted product expansions to the common column transformation

The selected entries use all the lifts and the same per-lift threshold.
The auxiliary columns of this transformed matrix must be integral
without using that threshold. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated)
open TerminalOriginalPrimeExponent (SourceData)
open Primes (prime)
open RationalPrimeMatrixReplay (productEntry replay_of_products)
open GaussianPolynomialDeterminantTerms (cell)
open RationalDeterminantPrimeIntegral (integral)

export LeanProofs.IPRA.Analysis.RationalPrimeMatrixReplay
  (entryReplay replay_term replay_integral columnReplay replay_matrix)

variable {M : PRAModel} {x : M.V}

def liftExpansion (Ω : Set (Fm PTm 1)) (z : SourceData) (p D B V m u : PTm 1) : Prop :=
  let P := RationalMatrixProductDeterminant.product
  let A := P (P D B m) V m
  ∀ i j : PTm 1, lt i m ∈ Ω → lt j m ∈ Ω →
    (lt j u ∈ Ω → productEntry Ω p z.lifts (cell A i j) (z.primeThreshold p)) ∧
    (le u j ∈ Ω → integral p (cell A i j) ∈ Ω)

theorem replay_of_lifts (gen : Generated M x) (z : SourceData) (p D B V m u : PTm 1)
    (hp : prime p ∈ theory M x)
    (rows : liftExpansion (theory M x) z p D B V m u) :
    columnReplay (theory M x) p D B V m u (ZT.ofNat z.lifts*z.primeThreshold p) := by
  intro i j hi hj
  obtain ⟨selected,aux⟩ := rows i j hi hj
  exact ⟨fun h => replay_of_products gen p z.lifts _ _ hp (selected h),aux⟩

#print axioms replay_of_lifts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
