import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeScalarSize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeHeight
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeFactors

/-! # Scalar contributions from the ramified ratios

Use a family with at most 5 r m² entries. Each entry may cost the
far cutoff. A squared product suffices for the auxiliary scalar.
The unsquared product occurs in the determinant of the chain. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open SignedPrimeHeight (Family Scale bound combine of_primes rounded square)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)
open TerminalDeterminantProduct (primeMajorant)
open TerminalEmbeddingSource (fees)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateExactFees (Arch)

variable {Γ : List (Fm PTm 1)}

def ramified (s : Scale) (A : Family) (n m r N T : PTm 1) :=
  le n (pairs m r) ⋏ A.each s n (ZT.ofNat (N*T))

theorem scalar_prices {s : Scale} {A : Family} {n m r N T b : PTm 1}
    (size : Γ ⊢[PRAAx] le (num 4*pairs m r*N) b)
    (h : Γ ⊢[PRAAx] ramified s A n m r N T) :
    Γ ⊢[PRAAx] bound s (A.archSum n) (A.feeSum n) (ZT.ofNat (T*b)) ⋏
      bound s (ZT.ofNat two*A.archSum n) (combine (A.feeSum n) (A.feeSum n) one)
        (ZT.ofNat (T*b)) := by
  have row := Family.sum (A := A) (s := s) (m := n) (H := ZT.ofNat (N*T)) h.andE₂
  have cost := mul_le_mul_right (N*T) h.andE₁
  unfold bound at row ⊢
  have twice := square (s := s) (a := A.archSum n) (A := A.feeSum n)
    (H := ZT.ofNat n*ZT.ofNat (N*T)) row
  unfold bound at twice
  have cap := mul_le_mul_left T size
  refine .andI ?_ ?_
  · ipra_zle zsl row + 𝔞 (s.K*s.c)*(sl cost + sl cap + 3*sl (zero_le (pairs m r*N*T)))
  · ipra_zle zsl twice + 𝔞 (s.K*s.c)*(2*sl cost + sl cap + 2*sl (zero_le (pairs m r*N*T)))

theorem auxiliary_price (o : SourceData) (z : Chart) (a : Arch)
    (K E M L ℓ : PTm 1)
    (degree : Γ ⊢[PRAAx] le one z.degree) (power : Γ ⊢[PRAAx] le one z.power)
    (hE : Γ ⊢[PRAAx] le one E) (level : Γ ⊢[PRAAx] le (K*o.base+one) ℓ) :
    let T := fact o.far*E*fact L
    let b := TerminalRateExactFees.budget a z o K M L
    (Γ ⊢[PRAAx] bound (scale o z K E M L) a.gamma (fees z.gamma one z.degree)
      (ZT.ofNat (T*o.base))) →
    (Γ ⊢[PRAAx] zle b.gamma (ZT.ofNat ℓ)) := by
  intro T b price
  have hc : Γ ⊢[PRAAx] le one z.clearing := Common.one_le_mul _ _ degree power
  have ht : Γ ⊢[PRAAx] le one T := Common.one_le_mul _ _
    (Common.one_le_mul _ _ (factorial_positive _) hE) (factorial_positive _)
  have paid := rounded (s := scale o z K E M L) hc (factorial_positive L) price
  change Γ ⊢[PRAAx] zle (ZT.ofNat T*(b.gamma-ZT.ofNat one))
    (ZT.ofNat K*ZT.ofNat (T*o.base)) at paid
  apply LeanProofs.IPRA.AlgebraTactics.zt_mul_le_cancel_nat_left ht
  ipra_zle zsl paid + 𝔞 T*sl level

theorem gamma_of_products (s : Inputs) (x t B p E M L : PTm 1) (z : Chart) (a : Arch)
    (A : Family) (n : PTm 1) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hE : Γ ⊢[PRAAx] le one E)
    (degree : Γ ⊢[PRAAx] le one z.degree) (power : Γ ⊢[PRAAx] le one z.power) :
    let o := data s x t B p
    let K := denominator s x t B
    let T := fact o.far*E*fact L
    let P := scale o z K E M L
    let b := TerminalRateExactFees.budget a z o K M L
    (Γ ⊢[PRAAx] ramified P A n o.lifts (auxiliaryRank x) o.far T) →
    (Γ ⊢[PRAAx] zle a.gamma (ZT.ofNat two*A.archSum n)) →
    (Γ ⊢[PRAAx] primeMajorant (fees z.gamma one z.degree)
      (combine (A.feeSum n) (A.feeSum n) one) P.N) →
    (Γ ⊢[PRAAx] zle b.gamma (ZT.ofNat (TerminalAmountReserve.level s x t B))) := by
  intro o K T P b rows real finite
  have h := (scalar_prices (scalar_size s x t B p srcF srcG large hB) rows).andE₂
  have funds := (cofinal s x t B p T right srcF srcG large hB).andE₁
  exact auxiliary_price o z a K E M L _ degree power hE funds
    (of_primes (M := M) (L := L) rfl h real finite (le_refl _))

#print axioms scalar_prices
#print axioms gamma_of_products
#print axioms auxiliary_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
