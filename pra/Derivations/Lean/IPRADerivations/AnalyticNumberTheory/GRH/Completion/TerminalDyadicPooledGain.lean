import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicPooledFees
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePooledThreshold

/-! # A local valuation bound on the original product of norms

Subtract the index allowance and the cost of the common row before
rounding the remaining error at the prime. Restoring the dyadic scales
then transfers the bound to the rational code used for the height. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct.DyadicLift

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open Primes (prime)
open RationalPrimeValuation (nonzero value)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open SignedPrimeHeight (LocalErrors Scale dyadicFamily pooled_threshold squareRow)
open TerminalCorrectedGram (Data)
open TerminalEmbeddingCost (amount)
open TerminalIndexNorm (multiplierGain multiplierTarget)
open TerminalIndexTable (row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateHeckeBudget (ProductData pairs)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)

variable {Γ : List (Fm PTm 1)} (F : DyadicLift) (z : SourceData) (P τ width r : PTm 1)
  (a : Data 1) (R₀ : PTm 1) (f : PTm 2) (d : LocalErrors) (p : PTm 1) (w : ZT 1)

def localBound :=
  let h := a.degree*P
  let i := row z P (τ*width) p (var 0)
  let X := ZT.ofNat two*(ZT.ofNat (h*r)*w) - ZT.ofNat two*ZT.ofNat (a.degree*i)
  let Y := value p (scalarPower (F.raw R₀ f z.lifts) P)
  zle (ZT.ofNat (pw two p)*(X-Y-ZT.ofNat z.lifts*F.rows.val p (var 0)-
    ZT.ofNat (h*d.copies*d.exponent*val p d.order))) (ZT.ofNat (h*d.remainder))

theorem pooled_gain (S : Scale) {q₁ q₂ : PTm 1}
    (hp : Γ ⊢[PRAAx] prime p) (h₁ : Γ ⊢[PRAAx] le two q₁) (h₂ : Γ ⊢[PRAAx] le two q₂)
    (hm : Γ ⊢[PRAAx] le one z.lifts) (prices : Γ ⊢[PRAAx] F.prices z.lifts S.K)
    (live : Γ ⊢[PRAAx] nonzero (F.raw R₀ f z.lifts))
    (low : Γ ⊢[PRAAx] F.localBound z P τ width r a R₀ f d p w) :
    let h := a.degree*P
    let v := a.columnCount
    let j := pairs z.lifts (auxiliaryRank cutoffCoordinate)
    let F' := F.pooled d h
    let W := F'.comparison.withOrders q₁ q₂
    let B := dyadicFamily S.K (monus z.far two) h
    let A : ProductData := ⟨B,j,F'.terms z S v,F'.cost,F'.rows⟩
    let G := squareRow B j
    let V := A.table z v
    let g := (W.ratios.auxiliary j).multiplier j
    let v₀ := (W.correction j).q v z.lifts
    let U := F.scaled R₀ f a.degree z.lifts
    Γ ⊢[PRAAx] multiplierGain z P τ width r a G V g v₀ U p w := by
  intro h v j F' W B A G V g v₀ U
  refine F.scaled_lower R₀ f a.degree z.lifts P (a.auxiliary r) v j
    (multiplierTarget z P τ width r a G V p w) hp h₁ h₂ prices live ?_
  let i := row z P (τ*width) p (var 0)
  let X := ZT.ofNat two*(ZT.ofNat (h*r)*w) - ZT.ofNat two*ZT.ofNat (a.degree*i)
  let Y := value p (scalarPower (F.raw R₀ f z.lifts) P)
  have paid : Γ ⊢[PRAAx] zle (X-ZT.ofNat (a.auxiliary r)*G.val p (var 0)-V.val p (var 0)) Y :=
    pooled_threshold F.rows d.order h d.copies d.exponent d.remainder S.K (monus z.far two)
      j p z.lifts (a.auxiliary r) v X Y hm low
  ipra_zle [multiplierTarget,amount,X,Y,h,i] zsl paid

#print axioms pooled_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct.DyadicLift
