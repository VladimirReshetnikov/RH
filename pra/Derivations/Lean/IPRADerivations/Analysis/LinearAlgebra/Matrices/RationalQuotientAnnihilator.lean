import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicAgreement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerCoefficientAgreement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerCompression

/-! # Annihilators on an approximate quotient

Matching the power traces of an integral matrix T with those of
an integral matrix B gives the characteristic polynomial of T
as an annihilator of B at a lower precision. Every split quotient
of B inherits this polynomial relation. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
set_option maxRecDepth 22100

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockTriangular (matMul_zero_left matMul_zero_right)
open RationalCharacteristicVariation (coefficients coefficients_monic coefficients_at
  coeff_of_traceSignature characteristic_monic_annihilator)
open RationalMatrixAlgebra
open RationalMatrixValuation (traceSignature subst_traceSignature modAt transAt symmAt
  leftAt rightAt congrAt)
open RationalPrimeDivisibility (agree_congr subst_agreesAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p k T B Q J A m r d y : PTm n}

theorem coefficientsAgree.of_traceSignature (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integralRect p T r r) (ib : Γ ⊢[PRAAx] integralRect p B r r)
    (eq : Γ ⊢[PRAAx] traceSignature p (k+r*r) r r T ≐ traceSignature p (k+r*r) r r B) :
    Γ ⊢[PRAAx] coefficientsAgree coefficients coefficients p k r (pairT T r) (pairT B r) := by
  unfold coefficientsAgree
  ipra_enter [hi] with [hp,it,ib,eq] using [subst_prime,subst_integralRect,subst_traceSignature,
    subst_agreesAt,subst_inst2,subst_pairT]
  exact agree_congr (coefficients_at _ _ _).eqSymm (coefficients_at _ _ _).eqSymm
    (coeff_of_traceSignature hp it ib eq (Order.le_of_lt_succ hi))

theorem monicAnnihilatorAt.of_traceSignature (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integralRect p T r r) (ib : Γ ⊢[PRAAx] integralRect p B r r)
    (eq : Γ ⊢[PRAAx] traceSignature p (k+r*r) r r T ≐ traceSignature p (k+r*r) r r B) :
    Γ ⊢[PRAAx] monicAnnihilatorAt coefficients p k B r r (pairT T r) :=
  monicAnnihilatorAt.of_agreement hp ib (coefficients_monic T r)
    (coefficientsAgree.of_traceSignature hp it ib eq) (characteristic_monic_annihilator B r)

theorem monicAnnihilatorAt.quotient (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B r r) (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (iq : Γ ⊢[PRAAx] integralRect p Q m r) (ij : Γ ⊢[PRAAx] integralRect p J r m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (sec : Γ ⊢[PRAAx] modAt p k (matMul Q J m r m) (identityMat m) m m)
    (act : Γ ⊢[PRAAx] modAt p k (matMul Q B m r r) (matMul A Q m m r) m r)
    (kill : Γ ⊢[PRAAx] monicAnnihilatorAt F p k B r d y) :
    Γ ⊢[PRAAx] monicAnnihilatorAt F p k A m d y := by
  refine .andI kill.andE₁ (transAt hp
    (scalarHorner_compressAt hp ia ib ij hf (le_refl _) sec (symmAt hp act)) ?_)
  exact congrAt hp (rightAt hp (leftAt hp iq kill.andE₂) ij) (matEq_refl _ _ _)
    (matEq_trans (matMul_congr_left J m r m (matMul_zero_right _ _ _ _)) (matMul_zero_left _ _ _ _))

#print axioms coefficientsAgree.of_traceSignature
#print axioms monicAnnihilatorAt.of_traceSignature
#print axioms monicAnnihilatorAt.quotient

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
