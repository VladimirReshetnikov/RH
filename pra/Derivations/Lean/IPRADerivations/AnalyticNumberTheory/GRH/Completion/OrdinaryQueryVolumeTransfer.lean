import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLeastVolume
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGlobalFees

/-! # Transfer global height bounds to a smaller signed volume row

The degree, power, prime range and logarithm weights are unchanged.
Adding the same valuation to both volume rows preserves the prime
comparison, so the signed weighted sum can only decrease. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (normColumn normColumn_at of_primes)
open TerminalCorrectedGram (Data)
open TerminalDeterminantProduct (chartFees primeMajorant prime_majorant_iff)
open TerminalEmbeddingSource (fees)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeExponent (SourceData)

variable {Γ : List (Fm PTm 1)} {M : PRAModel} {x : M.V}

theorem norm_column_mono (gen : Generated M x) (A V : ZB) (v h m N : PTm 1)
    (he : le one m ∈ theory M x) (small : primeMajorant A V N ∈ theory M x) :
    primeMajorant (fees (normColumn A v h) one m)
      (fees (normColumn V v h) one m) N ∈ theory M x := by
  apply (prime_majorant_iff gen _ _ N).mpr
  intro p hi hp
  have low := (prime_majorant_iff gen _ _ N).mp small p hi hp
  ipra_derive [he,low]
  have left := normColumn_at A v h m p (var 0) (by rw [at_variable]; exact he)
  have right := normColumn_at V v h m p (var 0) (by rw [at_variable]; exact he)
  ipra_zle zsl low with ZT.toZ_eq right - ZT.toZ_eq left

theorem chart_fees_mono (s : Inputs) (t B I k N j l : PTm 1)
    (z : SourceData) (P τ d r : PTm 1) (a : Data 1) (G A V : ZB) (g v : PTm 1)
    (basis : PTm 2) (γ R : ZT 1)
    (small : Γ ⊢[PRAAx] primeMajorant (fees (normColumn A v (a.degree*P)) one a.degree)
      (fees (normColumn V v (a.degree*P)) one a.degree) N)
    (paid : Γ ⊢[PRAAx] chartFees s t B I k N j l
      ((multiplierInput z P τ d a G V g v basis).chart r) γ R) :
    Γ ⊢[PRAAx] chartFees s t B I k N j l
      ((multiplierInput z P τ d a G A g v basis).chart r) γ R :=
  .andI paid.andE₁
    (of_primes (M := j) (L := l) rfl paid.andE₂
      (PolynomialBisection.zle_refl _) small (PolynomialBisection.zle_refl _))

#print axioms norm_column_mono
#print axioms chart_fees_mono

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
