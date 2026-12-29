import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayleyHamilton
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Foundations.BoundedInduction

/-! # A monic annihilator at every degree above the matrix size

The coefficients are read from the leading end. Appending zero
coefficients multiplies the characteristic polynomial by a power
of X. The Horner value has already vanished when the padding begins. -/

set_option autoImplicit false
set_option maxHeartbeats 1070000
set_option maxRecDepth 21800

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat subst_matAdd matAdd_congr_matEq
  matAdd_zero_left matMul_zero_left)
open RationalCharacteristicVariation (coefficients coefficients_monic cayley_hamilton monicAnnihilator)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra
open RationalMatrixScaling (scalarMat subst_scalarMat scaleMat_eq_mul_left)
open RationalNaturalScaling (scale_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i m D : PTm n}

def paddedCharacteristic : PTm 2 :=
  condVal (eqb (monus (var 0) (sndT (var 1))) zero)
    (inst2 coefficients (var 0) (var 1)) scalarZero

theorem paddedCharacteristic_at (A m i : PTm n) :
    Γ ⊢[PRAAx] inst2 paddedCharacteristic i (pairT A m) ≐
      condVal (eqb (monus i m) zero) (inst2 coefficients i (pairT A m)) scalarZero := by
  ipra_eval! [paddedCharacteristic,subst_condVal,subst_eqb,PTm.subst_monus,subst_inst2,subst_scalarZero]
  exact condVal_congr (.eqRefl _) (RationalCharacteristicVariation.coefficients_at A m i).eqSymm (.eqRefl _)

theorem paddedCharacteristic_eq (A : PTm n) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] inst2 paddedCharacteristic i (pairT A m) ≐ inst2 coefficients i (pairT A m) :=
  (paddedCharacteristic_at A m i).eqTrans (condVal_one (eqb_of_eq hi))

theorem paddedCharacteristic_zero (A : PTm n) (hi : Γ ⊢[PRAAx] lt m i) :
    Γ ⊢[PRAAx] inst2 paddedCharacteristic i (pairT A m) ≐ scalarZero :=
  (paddedCharacteristic_at A m i).eqTrans
    (condVal_zero (eqb_of_ne (.impI (le_lt_absurd _ .hyp0 hi.wk))))

private theorem padded_prefix (A : PTm n) (hd : Γ ⊢[PRAAx] le m D)
    (hi : Γ ⊢[PRAAx] le i (succ m)) :
    Γ ⊢[PRAAx] matEq (scalarHorner paddedCharacteristic A m D (pairT A m) i)
      (scalarHorner coefficients A m m (pairT A m) i) m m := by
  ipra_binduct_upto i using [subst_matEq,subst_scalarHorner,subst_pairT]
  · exact matEq_trans (scalarHorner_zero _ _ _ _ _) (matEq_symm (scalarHorner_zero _ _ _ _ _))
  ipra_step [ih,hj] with [hd,hi] using [subst_matEq,subst_scalarHorner,subst_pairT]
  ipra_scope j _ _ shifting [A,m]
  have h := Order.le_of_lt_succ (lt_of_lt_of_le hj hi)
  ipra_rw [scalarHorner_succ paddedCharacteristic A' m' (pairT A' m') (le_trans h hd),
    scalarHorner_succ coefficients A' m' (pairT A' m') h,paddedCharacteristic_eq A' h]
    using [subst_matEq,subst_matAdd,subst_scalarMat]
  exact matAdd_congr_matEq (matEq_refl _ _ _) (matMul_congr_left A' m' m' m' ih)

theorem scalarMat_zero (m : PTm n) :
    Γ ⊢[PRAAx] matEq (scalarMat scalarZero m) (zeroMat m m) m m :=
  ipra_chain matEq_trans with matEq_symm [
    ← matMul_id_right (scalarMat scalarZero m) m m,
    ← scaleMat_eq_mul_left scalarZero (identityMat m) m m,scale_zero (identityMat m) m m]

private theorem padded_zero (A : PTm n) (h : Γ ⊢[PRAAx] le (m+i) D) :
    Γ ⊢[PRAAx] matEq (scalarHorner paddedCharacteristic A m D (pairT A m) (succ (m+i)))
      (zeroMat m m) m m := by
  ipra_binduct_upto i using [subst_matEq,subst_scalarHorner,subst_pairT,subst_zeroMat]
  · ipra_rw [add_zero m] using [subst_matEq,subst_scalarHorner]
    exact matEq_trans (padded_prefix A (le_trans (le_add_right m i) h) (le_refl (succ m)))
      (cayley_hamilton A m)
  ipra_step [ih,hj] with [h] using [subst_matEq,subst_scalarHorner,subst_pairT,subst_zeroMat]
  ipra_scope j _ Δ shifting [A,m]
  have room := le_trans (add_le_add_left m' hj) h
  have past := Order.lt_succ_of_le (le_add_right (Γ := Δ) m' j)
  ipra_rw [add_succ m' j] at room
  ipra_rw [add_succ m' j,scalarHorner_succ paddedCharacteristic A' m' (pairT A' m') room,
    paddedCharacteristic_zero A' past] using [subst_matEq,subst_scalarHorner,subst_matAdd,subst_scalarMat]
  exact matEq_trans (matAdd_congr_matEq (scalarMat_zero m')
    (matEq_trans (matMul_congr_left A' m' m' m' ih) (matMul_zero_left _ _ _ _))) (matAdd_zero_left _ _ _)

theorem padded_annihilator (A : PTm n) (hd : Γ ⊢[PRAAx] le m D) :
    Γ ⊢[PRAAx] monicAnnihilator paddedCharacteristic A m D (pairT A m) := by
  refine .andI ((paddedCharacteristic_eq A (zero_le m)).eqTrans (coefficients_monic A m)) ?_
  have e := eq_add_of_le hd
  have z := padded_zero A (le_congr e (.eqRefl D) (le_refl D))
  ipra_rw [← e] at z using [subst_matEq,subst_scalarHorner]
  exact z

#print axioms paddedCharacteristic_at
#print axioms paddedCharacteristic_eq
#print axioms scalarMat_zero
#print axioms paddedCharacteristic_zero
#print axioms padded_annihilator

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
