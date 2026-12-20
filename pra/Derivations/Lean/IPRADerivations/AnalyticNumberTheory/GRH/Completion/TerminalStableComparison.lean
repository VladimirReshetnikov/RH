import IPRADerivations.Foundations.GeneratedModels.Derivations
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
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open TerminalModelNumerals (Generated)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalCorrectedGram (Data)
open TerminalGainPrice (at_variable)
open TerminalIndexSplit (chargedAction)
open TerminalModelPrimes (integral_iff pole)
open Primes (prime)
open TerminalIndexSplit (directPos directNeg)

variable {M : PRAModel} {x : M.V}
variable (s : SourceData) (τ h r : PTm 1) (f : Data 1)

theorem original_prices (p : PTm 1) (hp : prime p ∈ theory M x) :
    (¬ pole (theory M x) p (chargedAction s τ h r f p (var 0)) f.degree) ↔
      prices (theory M x) p (directPos s τ h r p (var 0)) (directNeg s r p (var 0)) (f.A r) f.degree := by
  rw [← integral_iff,← prices_iff]
  have v := of_derivation (ipra_uses [hp]) (standard_iff s τ h r f p (var 0) Prf.hyp0)
  simp only [at_variable] at v
  exact iff_def.mpr v

theorem basis_prices (gen : Generated M x) (p : PTm 1) (hp : prime p ∈ theory M x) :
    latticeAt (theory M x) p (chargedAction s τ h r f p (var 0)) f.degree ↔
      adapted (theory M x) p (directPos s τ h r p (var 0)) (directNeg s r p (var 0)) (f.A r) f.degree := by
  rw [← lattice_iff gen,← adapted_iff gen]
  have v := of_derivation (ipra_uses [hp]) (actual_iff s τ h r f p (var 0) Prf.hyp0)
  simp only [at_variable] at v
  exact iff_def.mpr v

#print axioms original_prices
#print axioms basis_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
