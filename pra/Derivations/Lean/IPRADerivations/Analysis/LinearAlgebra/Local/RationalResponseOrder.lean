import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledRestriction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictedDivisor
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFullRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct

/-! # Determinant orders from a rectangular factorization on a subspace

If V T = W R V, and R divided by p^t is integral at p, the charge
against k t is the order of a single divisor. Its definition uses
the image R V of the chosen subspace. Neither V nor a retraction
needs clearing. -/

set_option autoImplicit false
set_option maxHeartbeats 2140000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open RationalDivision (rationalEq_refl)
open RationalFullRankSolver (fullColumns full_columns_mul full_of_recovery)
open RationalLocalLattice (determinant_scaleMat_ratio_val)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalPrimeValuation (nonzero ratio value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W V R T m b k : PTm n}

theorem response_full
    (hv : Γ ⊢[PRAAx] fullColumns V m k)
    (act : Γ ⊢[PRAAx] matEq (matMul V T m k k)
      (matMul W (matMul R V b m k) m b k) m k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T k)) :
    Γ ⊢[PRAAx] fullColumns (matMul R V b m k) b k :=
  full_of_recovery (full_columns_mul hv (RationalFullRank.full_of_nonzero T k nz)) act

theorem response_order (t : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] fullColumns V m k)
    (act : Γ ⊢[PRAAx] matEq (matMul V T m k k)
      (matMul W (matMul R V b m k) m b k) m k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T k))
    (int : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p t.neg t.pos) R b m) b m) :
    let F := matMul R V b m k
    Γ ⊢[PRAAx] zle (ZT.ofNat k*t)
      (value p (determinant T k) + ZT.ofNat (val p (restrictedDivisor W F m b k))) := by
  intro F
  let s := ratio p t.neg t.pos
  let A := scaleMat s R b m
  let C := scaleMat s T k k
  let X := scaleMat s (identityMat k) k k
  have hf := response_full hv act nz
  have image : Γ ⊢[PRAAx] matEq (matMul F X b k k) (matMul A V b m k) b k :=
    ipra_chain matEq_trans [scaleMat_mul_left s F (identityMat k) b k k,
      scaleMat_congr_matEq (rationalEq_refl s) (matMul_id_right F b k),
      matEq_symm (scaleMat_mul_right s R V b m k)]
  have same : Γ ⊢[PRAAx] matEq (matMul V C m k k)
      (matMul W (matMul A V b m k) m b k) m k :=
    ipra_chain matEq_trans [scaleMat_mul_left s V T m k k,
      scaleMat_congr_matEq (rationalEq_refl s) act,
      matEq_symm (scaleMat_mul_left s W F m b k),
      matMul_congr_right W m b k (matEq_symm (scaleMat_mul_right s R V b m k))]
  have eq := determinant_scaleMat_ratio_val p T k t.neg t.pos hp nz
  have floor := det_floor_of_image hp hv hf int image same eq.andE₁
  have v : Γ ⊢[PRAAx] ZT.eq (value p (determinant C k))
      (ZT.ofNat k*(-t) + value p (determinant T k)) := eq.andE₂
  have cost := restrictedDivisor_val W m hp hf
  ipra_zle zsl floor with -ZT.toZ_eq v + natEq cost

#print axioms response_full
#print axioms response_order

end LeanProofs.IPRA.Analysis.RationalLocalClearing
