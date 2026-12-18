import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.AllowanceDenominator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPrimaryPrices

/-! # Spend the remaining right-hand allowance on the volume denominator

The volume is a rational constant with numerator one. Below the chosen
cutoff the denominator gets the positive part of the difference between
the allowance and the primary cost. At larger primes the denominator
costs nothing. The chosen cutoff is independent of the two ratios. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalMonicConstant (constant)
open RationalPrimeValuation (unitFraction unitFraction_residual unitFraction_nonzero value)
open RationalPrimeValuationOrder (zle_congr)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSample (liveRatio)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 2)}
variable (a : Data 1) (L r N : PTm 1) (z j : ZT 2) (d : PTm 2)

def volumeScale :=
  unitFraction (z - rightCost a L r (var 0) (var 1) j d) (var 0) N

def volumeTop := constant (volumeScale a L r N z j d) a.degree

theorem volume_live {Δ : List (Fm PTm 1)} (hm : Δ ⊢[PRAAx] le one a.degree) :
    Δ ⊢[PRAAx] liveRatio (volumeTop a L r N z j d) (unitBottom a) a.degree :=
  scalar_live hm (unitFraction_nonzero _ _ _)

theorem volume_bound (hp : Γ ⊢[PRAAx] prime (var 0))
    (right : Γ ⊢[PRAAx] zle (rightCost a L r (var 0) (var 1) j d) z) :
    Γ ⊢[PRAAx] zle (-value (var 0) (scalarAt (volumeScale a L r N z j d) (var 1)))
      (z - rightCost a L r (var 0) (var 1) j d) := by
  rw [show (var 1 : PTm 2) = Syn.shift (var 0 : PTm 1) from rfl,TerminalWeightedWitness.read]
  exact unitFraction_residual _ _ _ hp right

theorem pool_of_primary (C : PTm 1) (hp : Γ ⊢[PRAAx] prime (var 0))
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree (var 1)))
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients (var 0)
      (scalarAt (normalized a.generator a.degree) (var 1)) (scalarAt a.degree (var 1)))
    (hg : Γ ⊢[PRAAx] (gammaRange a L r).subst (fun _ => var 1))
    (hr : Γ ⊢[PRAAx] (primaryRanges a L).subst (fun _ => var 1))
    (tests : Γ ⊢[PRAAx] primaryTests a L r (var 0) (var 1) z j d) :
    Γ ⊢[PRAAx] poolTests a L (gammaTop a L r) (unitBottom a)
      (volumeTop a L r N z j d) (unitBottom a) r C (var 0) (var 1) z j d := by
  let A := gammaTop a L r
  let B := unitBottom a
  let X := volumeTop a L r N z j d
  have eq := computed_costs a L r A B X B C (var 0) (var 1) j d hr
  apply pool_of_gamma a L r X B C hp hm hf hg
  refine .andI (zle_congr eq.andE₁.eqSymm (ZT.derive rfl) tests.andE₁)
    (.andI (zle_congr eq.andE₂.eqSymm (ZT.derive rfl) tests.andE₂)
      (constant_fits a (volumeScale a L r N z j d) hp hm hf ?_))
  refine zle_congr (ZT.derive rfl) (ZT.derive ?_) (volume_bound a L r N z j d hp tests.andE₂)
  rw [ZT.toZ_sub,ZT.toZ_sub,ZT.toZ_eq eq.andE₂]

#print axioms volume_live
#print axioms volume_bound
#print axioms pool_of_primary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents
