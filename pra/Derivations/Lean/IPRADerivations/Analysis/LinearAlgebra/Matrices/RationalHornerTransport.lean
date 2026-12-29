import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarHornerIntegral
import IPRADerivations.Foundations.BoundedInduction

/-! # Transport of partial matrix Horner evaluations

Scalar coefficients commute with rectangular changes of coordinates.
At a prime, integral arguments and coefficients keep the intertwining
relation to the same precision even when the map has denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalMatrixScaling (scaleMat_eq_mul_left scaleMat_eq_mul_right)
open RationalMatrixDistributivity (matMul_add_left matMul_add_right)
open RationalMatrixValuation

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B S T m r p k i d y : PTm n}

theorem scalarHorner_intertwines (F : PTm 2) (y : PTm n) (hi : Γ ⊢[PRAAx] le i (succ d))
    (e : Γ ⊢[PRAAx] matEq (matMul A S m m r) (matMul S B m r r) m r) :
    Γ ⊢[PRAAx] matEq (matMul (scalarHorner F A m d y i) S m m r)
      (matMul S (scalarHorner F B r d y i) m r r) m r := by
  ipra_binduct_upto i using [subst_matEq,subst_matMul,subst_scalarHorner]
  · ipra_mat_expr [scalarHorner_zero F A m d y,scalarHorner_zero F B r d y]
  ipra_step [ih,hj] with [hi,e] using [subst_matEq,subst_matMul,subst_scalarHorner]
  ipra_scope j sh Δ shifting [A,B,m,r,y]
  have hjd := Order.le_of_lt_succ (lt_of_lt_of_le hj hi)
  ipra_rw [scalarHorner_succ F A' m' y' hjd,scalarHorner_succ F B' r' y' hjd]
    using [subst_matEq,subst_matMul]
  refine matEq_trans (matMul_add_left _ _ _ _ _ _)
    (matEq_trans (matAdd_congr_matEq ?_ ?_) (matEq_symm (matMul_add_right _ _ _ _ _ _)))
  · exact matEq_trans (matEq_symm (scaleMat_eq_mul_left _ _ _ _)) (scaleMat_eq_mul_right _ _ _ _)
  · refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_
    refine matEq_trans (matMul_congr_right _ _ _ _ e) ?_
    refine matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) ?_
    exact matEq_trans (matMul_congr_left _ _ _ _ ih) (matMul_assoc _ _ _ _ _ _ _)

theorem scalarHorner_conjugate (F : PTm 2) (A y : PTm n) (hi : Γ ⊢[PRAAx] le i (succ d))
    (st : Γ ⊢[PRAAx] matEq (matMul S T m r m) (identityMat m) m m)
    (ts : Γ ⊢[PRAAx] matEq (matMul T S r m r) (identityMat r) r r) :
    Γ ⊢[PRAAx] matEq (scalarHorner F (matMul (matMul S A m r r) T m r m) m d y i)
      (matMul (matMul S (scalarHorner F A r d y i) m r r) T m r m) m m := by
  have e := matMul_inverse_pair_right (matMul S A m r r) m ts
  have h := scalarHorner_intertwines F y hi e
  exact matEq_trans (matEq_symm (matMul_inverse_pair_right _ m st)) (matMul_congr_left T m r m h)

theorem scalarHorner_intertwinesAt (F : PTm 2) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hb : Γ ⊢[PRAAx] integralRect p B r r)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y) (hi : Γ ⊢[PRAAx] le i (succ d))
    (e : Γ ⊢[PRAAx] modAt p k (matMul A S m m r) (matMul S B m r r) m r) :
    Γ ⊢[PRAAx] modAt p k (matMul (scalarHorner F A m d y i) S m m r)
      (matMul S (scalarHorner F B r d y i) m r r) m r := by
  ipra_binduct_upto i using [subst_modAt,subst_matMul,subst_scalarHorner]
  · apply eqAt hp
    ipra_mat_expr [scalarHorner_zero F A m d y,scalarHorner_zero F B r d y]
  ipra_step [ih,hj] with [hp,ha,hb,hf,hi,e] using [subst_prime,subst_integralRect,
    subst_coefficientsIntegral,subst_modAt,subst_matMul,subst_scalarHorner]
  ipra_scope j sh Δ shifting [A,B,m,r,y]
  have hjd := Order.le_of_lt_succ (lt_of_lt_of_le hj hi)
  ipra_rw [scalarHorner_succ F A' m' y' hjd,scalarHorner_succ F B' r' y' hjd]
    using [subst_modAt,subst_matMul]
  refine congrAt hp ?_ (matMul_add_left _ _ _ _ _ _) (matEq_symm (matMul_add_right _ _ _ _ _ _))
  refine addAt hp (eqAt hp (matEq_trans (matEq_symm (scaleMat_eq_mul_left _ _ _ _))
    (scaleMat_eq_mul_right _ _ _ _))) ?_
  have h := leftAt hp (scalarHorner_integral F j hp ha hf) e
  exact transAt hp
    (congrAt hp h (matMul_assoc _ _ _ _ _ _ _) (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))
    (congrAt hp (rightAt hp ih hb) (matEq_refl _ _ _) (matMul_assoc _ _ _ _ _ _ _))

theorem scalarHorner_modAt (F : PTm 2) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hb : Γ ⊢[PRAAx] integralRect p B m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y) (hi : Γ ⊢[PRAAx] le i (succ d))
    (e : Γ ⊢[PRAAx] modAt p k A B m m) :
    Γ ⊢[PRAAx] modAt p k (scalarHorner F A m d y i) (scalarHorner F B m d y i) m m := by
  have h := congrAt hp e (matMul_id_right A m m) (matEq_symm (matMul_id_left B m m))
  exact congrAt hp (scalarHorner_intertwinesAt F hp ha hb hf hi h)
    (matEq_symm (matMul_id_right _ _ _)) (matMul_id_left _ _ _)

#print axioms scalarHorner_intertwines
#print axioms scalarHorner_conjugate
#print axioms scalarHorner_intertwinesAt
#print axioms scalarHorner_modAt

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
