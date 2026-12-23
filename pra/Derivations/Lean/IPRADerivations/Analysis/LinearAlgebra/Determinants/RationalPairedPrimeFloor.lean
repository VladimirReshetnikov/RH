import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantGramMatrix
import IPRADerivations.Core.LogicTactics

/-! # Comparing determinants through a locally integral pairing

The left and right transformations can be chosen independently.
The valuation cost of changing the metric is counted once. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Analysis.RationalDeterminantPrimeFloor

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalMatrixProductDeterminant (product)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- P and V pay two index charges and one combined auxiliary charge.
J is the matrix of the pairing before these changes. -/
def pairedCost (p Q P J V m : PTm n) (gain I A Z : ZT n) : Fm PTm n :=
  nonzero (determinant P m) ⋏ nonzero (determinant J m) ⋏ nonzero (determinant V m) ⋏
  zle (value p (determinant P m) + value p (determinant V m))
    (ZT.ofNat two*I + A - ZT.ofNat two*gain) ⋏
  zle (value p (determinant J m)) (value p Q + Z)

theorem paired_floor {p Q P J V m : PTm n} {gain I A Z : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (test : Γ ⊢[PRAAx] pairedCost p Q P J V m gain I A Z)
    (integral : Γ ⊢[PRAAx] integralMatrix p (product (product P J m) V m) m) :
    Γ ⊢[PRAAx] zle (ZT.ofNat two*gain - (ZT.ofNat two*I + A + Z)) (value p Q) := by
  unfold pairedCost at test
  ipra_rcases test as ⟨hP,hJ,hV,cost,ratio⟩
  have bound := two_sided_nonnegative p P J V m hp hP hJ hV integral
  ipra_zle zsl bound + zsl cost + zsl ratio

/-- On the same basis B, the change in Gram valuation comes entirely
from the change of metric. -/
theorem gram_metric_charge (p H D B m : PTm n) (Z : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hH : Γ ⊢[PRAAx] nonzero (determinant H m))
    (hD : Γ ⊢[PRAAx] nonzero (determinant D m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m))
    (cost : Γ ⊢[PRAAx] zle (value p (determinant D m)) (value p (determinant H m) + Z)) :
    Γ ⊢[PRAAx] zle (value p (determinant (gramMatrix D B m) m))
      (value p (determinant (gramMatrix H B m) m) + Z) := by
  have base := gram_matrix_value p H B m hp hH hB
  have alt := gram_matrix_value p D B m hp hD hB
  ipra_zle zsl cost with ZT.toZ_eq base.andE₂ - ZT.toZ_eq alt.andE₂

#print axioms paired_floor
#print axioms gram_metric_charge

end LeanProofs.IPRA.Analysis.RationalDeterminantPrimeFloor
