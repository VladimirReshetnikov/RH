import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCompletionOrder
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainCharges

/-! # Local order for chains assembled from single-lift determinants

Factor only the two normalized determinants. The short columns X
and their completion are the same in both computations. The sign of
each individual charge is retained, and the normalization by the
common source volume cancels. -/

set_option autoImplicit false
set_option maxHeartbeats 3950000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalChainVolume

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)
open RationalDivision (divide)
open RationalGramDefect (completed_lift_order)
open RationalLocalClearing (restrictionCost)
open RationalLocalDefect (optCarryGain optCarryGain_le_rowLatticeVal)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matMul integralRect)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (completeBasis completeBasis_nonzero_det)
open RationalPrimeValuation (nonzero value ratio nonzero_left)
open RationalPrimeValuationOrder (value_divide)
open RationalProductValues (regular charges)
open RationalScalarDeterminantGaussianEmbedding (determinant product)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A F A' F' h : PTm 2} {R : ZB}
  {p k N x y c c' h₀ v z S G D Z m X u j L : PTm n} {b : ZT n}

theorem short_chain_order (s : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] symmetric G k)
    (piv : Γ ⊢[PRAAx] positivePivots G k)
    (short : Γ ⊢[PRAAx] positivePivots (metricGram G X k u) u)
    (int : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p j zero) Z m k) m k)
    (hl : Γ ⊢[PRAAx] nonzero L)
    (ha : Γ ⊢[PRAAx] regular A N x) (hf : Γ ⊢[PRAAx] regular F N x)
    (hc : Γ ⊢[PRAAx] nonzero c)
    (ha' : Γ ⊢[PRAAx] regular A' N y) (hf' : Γ ⊢[PRAAx] regular F' N y)
    (hc' : Γ ⊢[PRAAx] nonzero c')
    (same : Γ ⊢[PRAAx] rationalEq (product A N x) (product A' N y))
    (e : Γ ⊢[PRAAx] rationalEq (divide (determinant G k) L) (volume A F c k N x))
    (e' : Γ ⊢[PRAAx] rationalEq (divide (determinant (metricGram D Z m k) k) L)
      (volume A' F' c' k N y))
    (h₀nz : Γ ⊢[PRAAx] nonzero h₀) (hnz : Γ ⊢[PRAAx] regular h N v)
    (scalar : Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (multiply (divide c c') h₀))) b)
    (costs : Γ ⊢[PRAAx] charges F F' h R p N S x y v z) :
    let Y := completeBasis G X k u
    let g := determinant (gramMatrix G Y k) k
    let q := multiplier h h₀ k N v
    let fee := restrictionCost p D Z m m k + two * (PTm.monus k u * j)
    let gain := optCarryGain p (matMul Z X m k u) m u s
    Γ ⊢[PRAAx] nonzero q ⋏ zle (ZT.ofNat S * (ZT.ofNat two * gain - ZT.ofNat fee))
      (ZT.ofNat S * (value p g + value p q) + R.sum N z + ZT.ofNat k * b) := by
  intro Y g q fee gain
  have base := symmetric_positive_nonzero G k sym piv
  have gram := gram_matrix_value p G Y k hp base (completeBasis_nonzero_det G X k u sym piv short)
  have cap := signed_cap hp ha hf hc ha' hf' hc' same e e' h₀nz hnz scalar costs
  have nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram D Z m k) k) :=
    nonzero_left (value_volume hp ha' hf' hc' e').andE₁
  have realVol := value_divide p _ _ hp base hl
  have localVol := value_divide p _ _ hp nz hl
  have change := value_divide p _ _ hp realVol.andE₁ localVol.andE₁
  have low := completed_lift_order hp nz sym piv short int
  have shift := optCarryGain_le_rowLatticeVal p _ m u s hp low.andE₁ low.andE₂.andE₁
  refine .andI cap.andE₁ ?_
  ipra_zle [fee,two,one] zsl cap.andE₂ + 𝔞 S * (zsl low.andE₂.andE₂ + 2 * zsl shift) with
    𝔞 S * (ZT.toZ_eq gram.andE₂ - ZT.toZ_eq change.andE₂ -
      ZT.toZ_eq realVol.andE₂ + ZT.toZ_eq localVol.andE₂)

#print axioms short_chain_order

end LeanProofs.IPRA.Analysis.RationalChainVolume
