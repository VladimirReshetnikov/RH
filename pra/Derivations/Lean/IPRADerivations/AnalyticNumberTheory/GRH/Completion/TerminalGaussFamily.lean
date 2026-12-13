import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussRational
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussChoices

/-! Use one rescaled monic multiple of the computed recurrence for an entire family of primes. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalIndexSplit (directPos directNeg chargedAction)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalCorrectedGram (Data)
open TerminalPrimeRecurrence (check check_iff polynomial)
open TerminalLatticeSlope (criterion)
open Primes (prime)
open TerminalLatticeBlocks (ascending)
open TerminalLatticeSample.Pairing (monic)
open RationalPolynomialProductGaussianEmbedding (product)
open Valuation (val)

variable {Γ : List (Fm PTm 1)}

variable (s : SourceData) (τ h r : PTm 1) (a : Data 1) (p T S Q M : PTm 1)

def certificate :=
  let P := normalized (polynomial r a) a.degree
  integralScale T S (product P (monic Q M) a.degree M) (a.degree+M)

def room := covers p (directPos s τ h r p (var 0)) (directNeg s r p (var 0)) T S

theorem check_of_certificate (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] le one T) (hs : Γ ⊢[PRAAx] le one S)
    (hc : Γ ⊢[PRAAx] room s τ h r p T S)
    (ok : Γ ⊢[PRAAx] certificate r a T S Q M) :
    Γ ⊢[PRAAx] check s τ h r a p := by
  have f := ((rational T S (ascending (polynomial r a) a.degree) Q a.degree M ht hs).iffMp ok).andE₁
  have e := paid_at _ _ _ _ _ _ _ hp ht hs hc f
  have u := of_paid p _ _ (polynomial r a) a.degree hp e
  exact (check_iff s τ h r a p hp).iffMpr ((criterion _ _ _ _ _).iffMp u)

#print axioms check_of_certificate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
