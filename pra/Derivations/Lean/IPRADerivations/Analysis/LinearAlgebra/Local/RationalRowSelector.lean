import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerOrbit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLeftEigenCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalStep

/-! # Selecting residue rows by a shifted matrix power

On a left eigenrow of T with eigenvalue b modulo q, the selector
acts by (b − a)^(q−1). Adding (q−1)a keeps all scalar codes natural. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalCyclicAction (power subst_power)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_power integer_add integer_identity integral_of_integer)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra (identityMat subst_identityMat integralRect matEq_refl matMul)
open RationalLocalModuleLength (peDivRect)
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (inRegAlg isRatAlg inRegAlg_add inRegAlg_scale inRegAlg_id)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q T m a b z L s E e : PTm n}

def rowSelector (q T m a : PTm n) :=
  power (matAdd T (scaleMat (natCode (pred q * a)) (identityMat m) m m) m m) m (pred q)

ipra_subst rowSelector [subst_power,subst_matAdd,subst_scaleMat,subst_natCode,subst_identityMat,
  PTm.subst_pred]

theorem rowSelector_integer (q a : PTm n) (ht : Γ ⊢[PRAAx] integerRect T m m) :
    Γ ⊢[PRAAx] integerRect (rowSelector q T m a) m m :=
  integer_power _ (integer_add ht (integer_scale _ (integer_identity m)))

theorem rowSelector_regular (q a : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (reg : Γ ⊢[PRAAx] inRegAlg E e m T) :
    Γ ⊢[PRAAx] inRegAlg E e m (rowSelector q T m a) :=
  regular_power _ alg (inRegAlg_add reg (inRegAlg_scale _ (inRegAlg_id E e m alg)))

theorem actsLeft_selector (hq : Γ ⊢[PRAAx] prime q) (ht : Γ ⊢[PRAAx] integerRect T m m)
    (il : Γ ⊢[PRAAx] integralRect q L s m) (read : Γ ⊢[PRAAx] actsLeft q one T L m s b)
    (res : Γ ⊢[PRAAx] rem (pw (b + pred q * a) (pred q)) q ≐ rem z q) :
    Γ ⊢[PRAAx] actsLeft q one (rowSelector q T m a) L m s z := by
  have shift := actsLeft_scale (pred q * a) hq (actsLeft_id one L m s hq)
  have hit := actsLeft_add hq read
    (actsLeft_congr hq (matEq_refl _ _ _) (Common.mul_one_right _) shift)
  have int := integer_add ht (integer_scale (pred q * a) (integer_identity m))
  refine actsLeft_rem hq il ?_ (actsLeft_power (pred q) hq (integral_of_integer hq int) hit)
  ipra_rw [Common.pw_one q] using [rem]
  exact res

theorem actsLeft_difference {k A B : PTm n} (hq : Γ ⊢[PRAAx] prime q)
    (x : Γ ⊢[PRAAx] actsLeft q k A L m s a) (y : Γ ⊢[PRAAx] actsLeft q k B L m s a) :
    Γ ⊢[PRAAx] peDivRect q k (matMul L (matSub A B m m) s m m) s m :=
  divide_integral hq (of_equal hq (matMul_sub_right _ _ _ _ _ _)
    (transAt hq x (symmAt hq y)))

#print axioms actsLeft_difference
#print axioms subst_rowSelector
#print axioms rowSelector_integer
#print axioms rowSelector_regular
#print axioms actsLeft_selector

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
