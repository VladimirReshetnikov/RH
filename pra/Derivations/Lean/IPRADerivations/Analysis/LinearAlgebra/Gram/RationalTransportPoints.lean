import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFiniteTransport

/-! # Valid local representatives and identity transport

Nonsingularity on the finite support gives nonsingularity at every
prime. Consequently the identity sends each valid point to itself
at any level. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra
open RationalMatrixValuation (eqAt subst_modAt)
open RationalPositiveDefiniteInverse (ratInv_mul_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def validPoint (L : PTm 2) (m D t : PTm n) :=
  Fm.all (le (var 0) (Syn.shift D) ⟶ prime (var 0) ⟶
    nonzero (determinant (inst2 L (var 0) (Syn.shift t)) (Syn.shift m)))

ipra_subst validPoint [subst_prime,subst_nonzero,subst_determinant,subst_inst2]

variable {L : PTm 2} {E a U h p m D t : PTm n}

theorem valid_at (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] validPoint L m D t) :
    Γ ⊢[PRAAx] nonzero (determinant (point L p D m t) m) := by
  ipra_rcases lt_or_le D p as large | small with [hp,f]
  · ipra_rw [point_gt L p D m t large] using [subst_nonzero,subst_determinant]
    exact symmetric_positive_nonzero _ _ (RationalIdentityMetric.sym m) (RationalIdentityMetric.pivots m)
  ipra_rw [point_le L p D m t small] using [subst_nonzero,subst_determinant]
  ipra_elim f at p with [small,hp] using [validPoint,subst_prime,subst_nonzero,subst_determinant,subst_inst2]

theorem change_refl (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] validPoint L m D t) :
    Γ ⊢[PRAAx] matEq (changeAt L p m D (identityMat m) t t) (identityMat m) m m := by
  unfold changeAt transport frame
  ipra_mat_mul [ratInv_mul_left _ m (valid_at hp f)]

theorem sends_refl (H K : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] validPoint L (U*h) D t) :
    Γ ⊢[PRAAx] sends L E a H U h D K (identityMat (U*h)) t t := by
  refine .andI (identity_isometry H U alg) (.andI ?_ ?_)
  · unfold integralThrough
    ipra_enter [_le,hp] with [f] using [subst_validPoint,subst_integralRect,subst_changeAt,subst_identityMat]
    exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (change_refl hp f) (integralRect_identityMat _ _ hp)
  unfold principalChange
  ipra_enter [_le,hp] with [f] using [subst_validPoint,subst_modAt,subst_changeAt,subst_identityMat]
  exact eqAt hp (change_refl hp f)

#print axioms subst_validPoint
#print axioms valid_at
#print axioms change_refl
#print axioms sends_refl

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
