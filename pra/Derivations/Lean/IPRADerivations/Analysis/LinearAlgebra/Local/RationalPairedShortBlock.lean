import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedOrder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCompletionOrder

/-! # Local bounds from the short columns of a proportional pairing

Apply the local form directly to a prime-dependent lift. The row
lattice order of that lift cancels against its contribution to the
coordinate completion. Only its action on the short columns and a
denominator for the extra columns enter the estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalDivision (divide)
open RationalGramDefect (completed_lift_order)
open RationalLocalClearing (restrictionCost)
open RationalLocalDefect (optCarryGain optCarryGain_le_rowLatticeVal)
open RationalLocalInversion (scaleMat)
open RationalLocalLattice (rowLatticeVal hasFullColRank)
open RationalMatrixAlgebra (matEq matMul integralRect)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (completeBasis completeBasis_nonzero_det)
open RationalPrimeValuation (nonzero value ratio)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V U m k X u j M p ρ D Z b : PTm n}
  (hp : Γ ⊢[PRAAx] prime p)
  (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
  (a : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k))
  (hm : Γ ⊢[PRAAx] nonzero M)
  (hr : Γ ⊢[PRAAx] nonzero ρ)
  (e : Γ ⊢[PRAAx] matEq (metricGram D Z b k) (scaleMat ρ (pairing H V U m k) k k) k k)
  (sym : Γ ⊢[PRAAx] symmetric (metricGram H V m k) k)
  (piv : Γ ⊢[PRAAx] positivePivots (metricGram H V m k) k)
  (short : Γ ⊢[PRAAx] positivePivots (metricGram (metricGram H V m k) X k u) u)
  (int : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p j zero) Z b k) b k)

include hp h a hm hr e sym piv short int

theorem paired_short_floor :
    let G := metricGram H V m k
    let g := determinant (gramMatrix G (completeBasis G X k u) k) k
    let extra := PTm.monus k u * j
    let W := matMul Z X b k u
    Γ ⊢[PRAAx] le u b ⋏ hasFullColRank p W b u ⋏
      zle (ZT.ofNat two * rowLatticeVal p W b u + ZT.ofNat k * value p (divide M ρ))
        (value p g + value p (multiplier H V U m k M) + ZT.ofNat (restrictionCost p D Z b b k)
          + ZT.ofNat (two * extra)) := by
  intro G g extra W
  have hy := completeBasis_nonzero_det G X k u sym piv short
  have eq := paired_product_order hp h a hy hm hr e
  have low := completed_lift_order hp eq.andE₁ sym piv short int
  refine .andI low.andE₁ (.andI low.andE₂.andE₁ ?_)
  ipra_zle [extra] zsl low.andE₂.andE₂ with ZT.toZ_eq eq.andE₂

theorem paired_short_test (s target : ZT n)
    (bound : Γ ⊢[PRAAx] zle
      (target + ZT.ofNat (restrictionCost p D Z b b k) + ZT.ofNat (two * (PTm.monus k u * j)))
      (ZT.ofNat two * optCarryGain p (matMul Z X b k u) b u s + ZT.ofNat k * value p (divide M ρ))) :
    let G := metricGram H V m k
    let g := determinant (gramMatrix G (completeBasis G X k u) k) k
    Γ ⊢[PRAAx] zle target (value p g + value p (multiplier H V U m k M)) := by
  intro G g
  have floor := paired_short_floor hp h a hm hr e sym piv short int
  have shift := optCarryGain_le_rowLatticeVal p _ b u s hp floor.andE₁ floor.andE₂.andE₁
  ipra_zle [two,one] zsl bound + 2 * zsl shift + zsl floor.andE₂.andE₂

#print axioms paired_short_floor
#print axioms paired_short_test

end LeanProofs.IPRA.Analysis.RationalLiftCompression
