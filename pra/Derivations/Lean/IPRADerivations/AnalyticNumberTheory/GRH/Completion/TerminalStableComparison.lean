import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStablePrices

/-! Interpret both the original and the adjusted coordinate tests at each prime, without choosing any functions on primes. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (ex_iff all_iff)
open TerminalContext (close Uses)
open TerminalRateAccount (prepend item row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalCorrectedGram (Data)
open TerminalGainPrice (at_variable)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalIndexSplit (chargedAction subst_chargedAction vectorWitness)
open TerminalStandardBasis (simple subst_simple)
open TerminalStandardTail (valid)
open TerminalModelPrimes (charge regularAt regular_iff positive_iff integral_iff pole contributes support relation_iff)
open TerminalPrimeRecurrence (required residual choices check of_check inactive shallow bonus deep)
open TerminalLatticeSample (fixed cutoff)
open Primes (prime)
open TerminalIndexSplit (directPos directNeg)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalWeightedOrbit (maps)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}
variable (s : SourceData) (τ h r : PTm 1) (f : Data 1)

private theorem read_iff (φ ψ : Fm PTm 1) (v : Fm.iff φ ψ ∈ theory M x) :
    φ ∈ theory M x ↔ ψ ∈ theory M x := ⟨v.1,v.2⟩

theorem original_prices (gen : Generated M x) (p : PTm 1) (hp : prime p ∈ theory M x) :
    (¬ pole (theory M x) p (chargedAction s τ h r f p (var 0)) f.degree) ↔
      prices (theory M x) p (directPos s τ h r p (var 0)) (directNeg s r p (var 0)) (f.A r) f.degree := by
  rw [← integral_iff gen,← prices_iff gen]
  have use := prepend hp (by simp [Uses] : Uses (theory M x) [])
  have v := close (maximal M x) use (standard_iff s τ h r f p (var 0) (item use 0))
  simp only [at_variable] at v
  exact read_iff _ _ v

theorem basis_prices (gen : Generated M x) (p : PTm 1) (hp : prime p ∈ theory M x) :
    latticeAt (theory M x) p (chargedAction s τ h r f p (var 0)) f.degree ↔
      adapted (theory M x) p (directPos s τ h r p (var 0)) (directNeg s r p (var 0)) (f.A r) f.degree := by
  rw [← lattice_iff gen,← adapted_iff gen]
  have use := prepend hp (by simp [Uses] : Uses (theory M x) [])
  have v := close (maximal M x) use (actual_iff s τ h r f p (var 0) (item use 0))
  simp only [at_variable] at v
  exact read_iff _ _ v

#print axioms original_prices
#print axioms basis_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
