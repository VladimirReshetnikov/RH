import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportPoints
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalProduct

/-! # Composition of rational changes at a principal level

The finite tests for the two inputs may have different cutoffs.
Extend integrality to all primes before testing the product. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (subst_val)
open RationalMatrixAlgebra
open RationalMatrixValuation (subst_modAt eqAt transAt principal_product)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L : PTm 2} {E a H U h p m D K γ δ t u v : PTm n}

theorem change_mul (γ δ t v : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (mid : Γ ⊢[PRAAx] validPoint L m D u) :
    Γ ⊢[PRAAx] matEq (changeAt L p m D (matMul γ δ m m m) t v)
      (matMul (changeAt L p m D γ t u) (changeAt L p m D δ u v) m m m) m m :=
  matEq_symm (transport_mul γ δ (valid_at hp mid))

theorem sends_mul (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (mid : Γ ⊢[PRAAx] validPoint L (U*h) D u)
    (l : Γ ⊢[PRAAx] sends L E a H U h D K γ t u)
    (r : Γ ⊢[PRAAx] sends L E a H U h D K δ u v) :
    Γ ⊢[PRAAx] sends L E a H U h D K (matMul γ δ (U*h) (U*h) (U*h)) t v := by
  refine .andI (isometry_mul alg.andE₁ l.andE₁ r.andE₁) (.andI ?_ ?_)
  · unfold integralThrough
    ipra_enter [_le,hp] with [mid,l,r] using [subst_validPoint,subst_sends,subst_prime,
      subst_integralRect,subst_changeAt,subst_matMul]
    ipra_scope p _ _ shifting [γ,δ,t,v]
    exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (change_mul γ' δ' t' v' hp mid)
      (integralRect_matMul _ _ _ _ _ _ hp (change_integral l.andE₂.andE₁ hp)
        (change_integral r.andE₂.andE₁ hp))
  unfold principalChange
  ipra_enter [leK,hp] with [mid,l,r] using [subst_validPoint,subst_sends,subst_prime,
    subst_modAt,subst_val,subst_changeAt,subst_matMul,subst_identityMat]
  ipra_scope p _ _ shifting [γ,δ,t,v]
  exact transAt hp (eqAt hp (change_mul γ' δ' t' v' hp mid))
    (principal_product hp (change_integral l.andE₂.andE₁ hp)
      (principal_change_at l.andE₂.andE₂ hp leK) (principal_change_at r.andE₂.andE₂ hp leK))

#print axioms change_mul
#print axioms sends_mul

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
