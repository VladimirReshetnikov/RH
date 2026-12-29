import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerTraceResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss

/-! # Replacing a quotient action at a finite prime

Given a quotient map Q and a section J modulo a prime power, the
correction (JZ − TJ)Q changes the quotient action from W to Z.
The old action and the section need only satisfy congruences. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockTriangular (matAdd subst_matAdd integralRect_matAdd)
open RationalCyclicAction (power subst_power power_zero power_succ power_integral)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub integralRect_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k T Q J W Z r m : PTm n}

def replaceQuotient (T Q J Z r m : PTm n) :=
  let V := matSub (matMul J Z r m m) (matMul T J r r m) r m
  matAdd T (matMul V Q r m r) r r

ipra_subst replaceQuotient [subst_matAdd,subst_matMul,subst_matSub]

theorem replaceQuotient.integral (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integralRect p T r r) (iq : Γ ⊢[PRAAx] integralRect p Q m r)
    (ij : Γ ⊢[PRAAx] integralRect p J r m) (iz : Γ ⊢[PRAAx] integralRect p Z m m) :
    Γ ⊢[PRAAx] integralRect p (replaceQuotient T Q J Z r m) r r :=
  integralRect_matAdd _ _ _ _ _ hp it (integralRect_matMul _ _ _ _ _ _ hp
    (integralRect_matSub hp (integralRect_matMul _ _ _ _ _ _ hp ij iz)
      (integralRect_matMul _ _ _ _ _ _ hp it ij)) iq)

theorem quotient_compressAt (hp : Γ ⊢[PRAAx] prime p)
    (ij : Γ ⊢[PRAAx] integralRect p J r m) (iw : Γ ⊢[PRAAx] integralRect p W m m)
    (sec : Γ ⊢[PRAAx] modAt p k (matMul Q J m r m) (identityMat m) m m)
    (act : Γ ⊢[PRAAx] modAt p k (matMul Q T m r r) (matMul W Q m m r) m r) :
    Γ ⊢[PRAAx] modAt p k (matMul (matMul Q T m r r) J m r m) W m m :=
  transAt hp (rightAt hp act ij) (congrAt hp (leftAt hp iw sec)
    (matMul_assoc _ _ _ _ _ _ _) (matMul_id_right _ _ _))

theorem replaceQuotient.action (hp : Γ ⊢[PRAAx] prime p)
    (iq : Γ ⊢[PRAAx] integralRect p Q m r) (ij : Γ ⊢[PRAAx] integralRect p J r m)
    (iw : Γ ⊢[PRAAx] integralRect p W m m) (iz : Γ ⊢[PRAAx] integralRect p Z m m)
    (sec : Γ ⊢[PRAAx] modAt p k (matMul Q J m r m) (identityMat m) m m)
    (act : Γ ⊢[PRAAx] modAt p k (matMul Q T m r r) (matMul W Q m m r) m r) :
    Γ ⊢[PRAAx] modAt p k (matMul Q (replaceQuotient T Q J Z r m) m r r)
      (matMul Z Q m m r) m r := by
  have c := quotient_compressAt hp ij iw sec act
  have h := addAt hp act (rightAt hp (addAt hp (rightAt hp sec iz) (symmAt hp c)) iq)
  unfold replaceQuotient
  refine of_equal hp ?_ h
  ipra_mat_expr

theorem quotient_powerAt (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integralRect p T r r) (iw : Γ ⊢[PRAAx] integralRect p W m m)
    (act : Γ ⊢[PRAAx] modAt p k (matMul Q T m r r) (matMul W Q m m r) m r) :
    Γ ⊢[PRAAx] modAt p k (matMul Q (power T r i) m r r)
      (matMul (power W m i) Q m m r) m r := by
  ipra_binduct i using [subst_modAt,subst_matMul,subst_power]
  · ipra_rw* [power_zero] using [subst_modAt,subst_matMul]
    exact eqAt hp (matEq_trans (matMul_id_right _ _ _) (matEq_symm (matMul_id_left _ _ _)))
  ipra_step [ih] with [hp,it,iw,act] using [subst_prime,subst_integralRect,
    subst_modAt,subst_matMul,subst_power]
  ipra_scope j _ _
  ipra_rw* [power_succ] using [subst_modAt,subst_matMul]
  have e := rightAt hp act (power_integral _ _ _ j hp it)
  exact transAt hp (congrAt hp e (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matMul_assoc _ _ _ _ _ _ _)) (congrAt hp (leftAt hp iw ih)
      (matEq_refl _ _ _) (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))

#print axioms replaceQuotient.integral
#print axioms quotient_compressAt
#print axioms replaceQuotient.action
#print axioms quotient_powerAt

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
