import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarHornerIntegral
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalScalar
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorner

/-! # Reducing partial Horner evaluations modulo a prime power

The rational recurrence multiplies on the right, whereas the packed
recurrence multiplies on the left. The partial polynomial already
commutes with its argument over the residue ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (matAdd integralRect_zeroMat)
open RationalMatrixAlgebra (matMul integralRect subst_integralRect integralRect_matMul)
open RationalMatrixHorner (scalarHorner subst_scalarHorner scalarHorner_zero scalarHorner_succ
  integralRect_scalarMat scalarHorner_integral coefficientsIntegral subst_coefficientsIntegral
  coefficientsIntegral_at)
open RationalMatrixScaling (scalarMat)
open RationalPrimeDivisibility (scalarResidue subst_scalarResidue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m A d y i S H : PTm n}

def residueCoefficients (F : PTm 2) : PTm 2 :=
  let w := sndT (var 1)
  scalarResidue (fstT (var 1)) (fstT w) (inst2 F (var 0) (sndT w))

theorem residueCoefficients_at (F : PTm 2) (p k y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (residueCoefficients F) i (pairT p (pairT k y)) ≐
      scalarResidue p k (inst2 F i y) := by
  ipra_eval! [residueCoefficients,subst_scalarResidue,subst_inst2]

private theorem pack_step (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hh : Γ ⊢[PRAAx] integralRect p H m m)
    (hs : Γ ⊢[PRAAx] RationalDeterminantPrimeIntegral.integral p S) :
    Γ ⊢[PRAAx] localPack p k m m (matAdd (scalarMat S m) (matMul H A m m m) m m) ≐
      add (pw p k) m m (mul (pw p k) m m m (localPack p k m m H) (localPack p k m m A))
        (scalarMatrix (pw p k) m (scalarResidue p k S)) := by
  refine (localPack_add k hp (integralRect_scalarMat m hp hs)
    (integralRect_matMul _ _ _ _ _ _ hp hh ha)).eqTrans ?_
  ipra_rw [localPack_scalarMat (s := S) m hp hk,localPack_mul k hp hh ha] using [subst_add]
  exact add_comm _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)

private theorem pack_next (F : PTm 2) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (hi : Γ ⊢[PRAAx] le i d)
    (ih : Γ ⊢[PRAAx] localPack p k m m (scalarHorner F A m d y i) ≐
      horner (residueCoefficients F) (pw p k) m (localPack p k m m A) (pairT p (pairT k y)) i) :
    Γ ⊢[PRAAx] localPack p k m m (scalarHorner F A m d y (succ i)) ≐
      horner (residueCoefficients F) (pw p k) m (localPack p k m m A) (pairT p (pairT k y)) (succ i) := by
  ipra_rw [scalarHorner_succ F A m y hi] using [subst_localPack]
  refine ipra_chain [pack_step hp hk ha (scalarHorner_integral F i hp ha hf)
    (coefficientsIntegral_at F hf hi),?_,← horner_succ _ _ _ _ _ _]
  unfold hornerStep
  ipra_rw [ih,residueCoefficients_at F p k y i,horner_commute (residueCoefficients F)
    (pairT p (pairT k y)) i (le_trans hp.andE₁ (le_base_pw hk)) (localPack_lt k m m A hp)]
    using [subst_add,subst_mul,subst_scalarMatrix]

theorem localPack_horner (F : PTm 2) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (hi : Γ ⊢[PRAAx] le i (succ d)) :
    Γ ⊢[PRAAx] localPack p k m m (scalarHorner F A m d y i) ≐
      horner (residueCoefficients F) (pw p k) m (localPack p k m m A) (pairT p (pairT k y)) i := by
  ipra_induct_upto i using [subst_localPack,subst_scalarHorner,subst_horner]
  · exact ipra_chain [localPack_congr k hp (scalarHorner_integral F zero hp ha hf)
      (integralRect_zeroMat _ _ _ hp) (scalarHorner_zero _ _ _ _ _),
      localPack_zero k m m hp,← horner_zero _ _ _ _ _]
  ipra_step [ih,hj] with [hp,hk,ha,hf,hi] using [Fermat.subst_prime,subst_integralRect,
    subst_coefficientsIntegral,subst_localPack,subst_scalarHorner,subst_horner,subst_pairT,subst_ap2]
  exact pack_next F hp hk ha hf (Order.le_of_lt_succ (lt_of_lt_of_le hj hi)) ih

#print axioms residueCoefficients_at
#print axioms localPack_horner

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
