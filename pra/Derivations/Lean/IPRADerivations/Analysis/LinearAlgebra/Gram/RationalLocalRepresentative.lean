import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalClassFactor
import IPRADerivations.Foundations.GuardedTotalization

/-! # Local representatives extended by the identity beyond a bound -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open RationalBlockAlgebraDeterminant (isBlockAlgMat_id)
open RationalGramPullback (metricGram_id_basis)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalStarAlgebraTraceForm (isCommRatAlg blockMetric)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def point (L : PTm 2) (p D m t : PTm n) :=
  sel (eqb (monus p D) zero) (inst2 L p t) (identityMat m)

ipra_subst point [sel,subst_eqb,subst_inst2,subst_identityMat]

theorem point_le (L : PTm 2) (p D m t : PTm n) (hp : Γ ⊢[PRAAx] le p D) :
    Γ ⊢[PRAAx] point L p D m t ≐ inst2 L p t :=
  sel_one (eqb_of_eq hp)

theorem point_gt (L : PTm 2) (p D m t : PTm n) (hp : Γ ⊢[PRAAx] lt D p) :
    Γ ⊢[PRAAx] point L p D m t ≐ identityMat m :=
  sel_zero (eqb_of_ne (.impI (le_lt_absurd _ Prf.hyp0 hp.wk)))

theorem identity_isometry {E a h : PTm n} (H U : PTm n)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) :
    Γ ⊢[PRAAx] isometry E a H U h (identityMat (U*h)) :=
  .andI (.andI (isBlockAlgMat_id E a U h alg.andE₁)
    (symmetric_positive_nonzero _ _ (RationalIdentityMetric.sym (U*h))
      (RationalIdentityMetric.pivots (U*h))))
    (metricGram_id_basis (blockMetric H U h) (U*h))

#print axioms subst_point
#print axioms point_le
#print axioms point_gt
#print axioms identity_isometry

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
