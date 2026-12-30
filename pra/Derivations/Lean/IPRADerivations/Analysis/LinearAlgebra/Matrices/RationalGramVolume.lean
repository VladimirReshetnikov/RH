import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantGramMatrix
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeFloor

/-! # Changing the metric in a Gram determinant comparison

The two operators A and B need only have the same determinant.
In a common basis Y the Gram determinants for HA and KB differ
in valuation by precisely the change from det H to det K. This
allows a local calculation in KB without evaluating det A or det Y. -/

set_option autoImplicit false
set_option maxHeartbeats 985000
set_option maxRecDepth 19600

namespace LeanProofs.IPRA.Analysis.RationalGramVolume

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)
open RationalDeterminantPrimeFloor (product_value two_sided_nonnegative)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalMatrixProductDeterminant (product determinant_product)
open RationalPrimeValuation (nonzero value congr_value nonzero_left nonzero_right
  nonzero_iff_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H A K B Y m : PTm n}

theorem change_metric (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero (determinant (product H A m) m))
    (hk : Γ ⊢[PRAAx] nonzero (determinant K m))
    (hy : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (same : Γ ⊢[PRAAx] rationalEq (determinant B m) (determinant A m)) :
    let F := gramMatrix (product H A m) Y m
    let G := gramMatrix (product K B m) Y m
    Γ ⊢[PRAAx] nonzero (determinant G m) ⋏
      ZT.eq (value p (determinant F m) + value p (determinant K m))
        (value p (determinant G m) + value p (determinant H m)) := by
  intro F G
  have mul := (nonzero_iff_of_rationalEq (determinant_product H A m)).iffMp ha
  have eq := congr_value p _ _ hp (nonzero_right mul) same
  have left := product_value p H A m hp (nonzero_left mul) (nonzero_right mul)
  have right := product_value p K B m hp hk eq.andE₁
  have f := gram_matrix_value p _ Y m hp ha hy
  have g := gram_matrix_value p _ Y m hp right.andE₁ hy
  refine .andI g.andE₁ ?_
  ipra_lc ZT.toZ_eq f.andE₂ - ZT.toZ_eq g.andE₂ + ZT.toZ_eq left.andE₂ -
    ZT.toZ_eq right.andE₂ - ZT.toZ_eq eq.andE₂

theorem integral_bound {U V : PTm n} {target allowance : ZT n}
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero (determinant (product H A m) m))
    (hk : Γ ⊢[PRAAx] nonzero (determinant K m))
    (hy : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (same : Γ ⊢[PRAAx] rationalEq (determinant B m) (determinant A m))
    (hu : Γ ⊢[PRAAx] nonzero (determinant U m))
    (hv : Γ ⊢[PRAAx] nonzero (determinant V m))
    (integral : Γ ⊢[PRAAx] integralMatrix p
      (product (product U (gramMatrix (product K B m) Y m) m) V m) m)
    (cost : Γ ⊢[PRAAx] zle (target + value p (determinant K m) +
      value p (determinant U m) + value p (determinant V m))
      (value p (determinant H m) + allowance)) :
    Γ ⊢[PRAAx] zle target (value p (determinant (gramMatrix (product H A m) Y m) m) +
      allowance) := by
  have shift := change_metric hp ha hk hy same
  have bound := two_sided_nonnegative p U _ V m hp hu shift.andE₁ hv integral
  ipra_zle zsl bound + zsl cost with ZT.toZ_eq shift.andE₂

#print axioms change_metric
#print axioms integral_bound

end LeanProofs.IPRA.Analysis.RationalGramVolume
