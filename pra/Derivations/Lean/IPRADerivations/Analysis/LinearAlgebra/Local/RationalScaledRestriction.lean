import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictedClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # A signed valuation bound on a stable summand

Scale the ambient operator by p^(-t) and measure the cost of clearing
its denominators on the saturated span of V. The possible deficit from
k times the chosen order is bounded by this cost, even when V and the
retraction both have denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (restricted)
open RationalDivision (rationalEq_refl)
open RationalFullRankSolver (full_of_left_inverse)
open RationalLocalLattice (determinant_scaleMat_ratio_val)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalPrimeValuation (nonzero ratio value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U P V L T b k : PTm n}

theorem scaled_restriction_floor (t : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] restricted U P V L T b k)
    (hn : Γ ⊢[PRAAx] nonzero (determinant T k)) :
    let A := scaleMat (ratio p t.neg t.pos) U b b
    Γ ⊢[PRAAx] zle (ZT.ofNat k*t)
      (value p (determinant T k) + ZT.ofNat (restrictionCost p A V b b k)) := by
  intro A
  let s := ratio p t.neg t.pos
  let C := scaleMat s T k k
  have hv := full_of_left_inverse h.andE₂.andE₁
  have id := matMul_id_left (Γ := Γ) V b k
  have image := matEq_trans (matMul_id_right V b k) (matEq_symm id)
  have act : Γ ⊢[PRAAx] matEq (matMul V C b k k)
      (matMul A (matMul (identityMat b) V b b k) b b k) b k :=
    ipra_chain matEq_trans [scaleMat_mul_left s V T b k k,
      scaleMat_congr_matEq (rationalEq_refl s) (matEq_symm h.andE₁),
      matEq_symm (scaleMat_mul_right s U V b b k),
      matMul_congr_right A b b k (matEq_symm id)]
  have eq := determinant_scaleMat_ratio_val p T k t.neg t.pos hp hn
  have floor := det_floor_of_image hp hv hv (integralRect_identityMat p b hp) image act eq.andE₁
  have v : Γ ⊢[PRAAx] ZT.eq (value p (determinant C k))
      (ZT.ofNat k*(-t) + value p (determinant T k)) := eq.andE₂
  ipra_zle zsl floor with -ZT.toZ_eq v

#print axioms scaled_restriction_floor

end LeanProofs.IPRA.Analysis.RationalLocalClearing
