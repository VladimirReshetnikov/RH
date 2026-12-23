import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPairedFactors
import IPRADerivations.Core.SignedLinearCombination

/-! # Prime valuation of the paired determinant factor

Each valuation occurs once per lift and once per copy of the outer power. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (nearRank)
open Primes (prime)
open RationalDividedPowers (iterated)
open RationalPrimeValuation (nonzero value value_multiply value_power subst_value)
open RationalScalarPowerGaussianEmbedding (subst_power)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower

variable {Γ : List (Fm PTm 1)}

theorem power_value (w : NormPair) (p : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (gram : Γ ⊢[PRAAx] nonzero w.gram) (lifts : Γ ⊢[PRAAx] nonzero w.lifts) :
    Γ ⊢[PRAAx] ZT.eq (value p (scalarPower w.factors.original w.factors.power))
      (ZT.ofNat (nearRank cutoffCoordinate*w.factors.power)*(value p w.gram+value p w.lifts)) := by
  have pair := value_multiply p w.gram w.lifts hp gram lifts
  have raised := value_power p _ (nearRank cutoffCoordinate*w.factors.power) hp pair.andE₁
  ipra_rw [w.original_eq,iterated] using
    [subst_power,subst_value,ZT.subst_ofNat,ZT.subst_mul,ZT.subst_add]
  have h := ZT.toZ_eq raised.andE₂
  rw [ZT.toZ_mul, ZT.toZ_eq pair.andE₂, ← ZT.toZ_mul] at h
  exact ZT.derive h

#print axioms power_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
