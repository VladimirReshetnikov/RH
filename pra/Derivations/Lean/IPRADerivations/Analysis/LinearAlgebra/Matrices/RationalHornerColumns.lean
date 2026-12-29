import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStandardColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayleyHamilton

/-! # The columns of a monic Horner evaluation

Apply each of the d nonterminal Horner values to one vector.
The first column is that vector itself. The missing next column
at index d is zero when the polynomial annihilates the matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open RationalBlockTriangular (zeroMat subst_zeroMat matAdd_zero_right matMul_zero_left
  matMul_zero_right matAdd_congr_matEq)
open RationalCharacteristicVariation (monicAnnihilator)
open RationalColumnList (pack subst_pack axis subst_axis apply_axis)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_eq_mul_left scaleMat_one subst_scalarMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {A m d y j : PTm n}

private def prefixBody (F : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  let m := sndT u
  let H := scalarHorner F (fstT u) m (fstT v) (fstT (sndT v)) (succ (var 0))
  matMul H (sndT (sndT v)) m m one

def prefixMap (F : PTm 2) (A m d y v : PTm n) :=
  pack (prefixBody F) m d (pairT (pairT A m) (pairT d (pairT y v)))

ipra_subst prefixMap [subst_pack,subst_pairT]

theorem prefixMap_column (F : PTm 2) (A m y v : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] matEq (matMul (prefixMap F A m d y v) (axis d j) m d one)
      (matMul (scalarHorner F A m d y (succ j)) v m m one) m one := by
  refine matEq_trans (apply_axis (prefixBody F) m _ hj) (matEq_of_eq ?_)
  ipra_eval! [prefixBody,subst_matMul,subst_scalarHorner]

theorem scalarHorner_monic (A m d : PTm n) (h : Γ ⊢[PRAAx] inst2 F zero y ≐ scalarOne) :
    Γ ⊢[PRAAx] matEq (scalarHorner F A m d y one) (identityMat m) m m := by
  ipra_rw [scalarHorner_succ F A m y (zero_le d),h] using [subst_matEq,
    RationalBlockTriangular.subst_matAdd,subst_scalarMat]
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_trans
    (matMul_congr_left A m m m (scalarHorner_zero F A m d y)) (matMul_zero_left _ _ _ _))) ?_
  exact ipra_chain matEq_trans with matEq_symm [matAdd_zero_right _ _ _,← matMul_id_right _ _ _,
    ← scaleMat_eq_mul_left scalarOne (identityMat m) m m,scaleMat_one _ _ _]

theorem prefixMap_first (v : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] monicAnnihilator F A m d y) :
    Γ ⊢[PRAAx] matEq (matMul (prefixMap F A m d y v) (axis d zero) m d one) v m one :=
  matEq_trans (prefixMap_column F A m y v hd) (matEq_trans
    (matMul_congr_left v m m one (scalarHorner_monic A m d h.andE₁)) (matMul_id_left _ _ _))

theorem prefixMap_next (v : PTm n) (hj : Γ ⊢[PRAAx] lt j d)
    (h : Γ ⊢[PRAAx] monicAnnihilator F A m d y) :
    let t := condVal (eqb (succ j) d) (zeroMat d one) (axis d (succ j))
    Γ ⊢[PRAAx] matEq (matMul (prefixMap F A m d y v) t m d one)
      (matMul (scalarHorner F A m d y (succ (succ j))) v m m one) m one := by
  ipra_cases (lt_or_eq_of_le hj) as [low,last] with [h]
  · ipra_rw [condVal_zero (eqb_of_ne (Common.ne_of_lt low))] using [subst_matEq,subst_matMul]
    exact prefixMap_column F A m y v low
  ipra_rw [condVal_one (eqb_of_eq last),last] using [subst_matEq,subst_matMul,subst_scalarHorner]
  exact ipra_chain matEq_trans with matEq_symm [matMul_zero_right _ _ _ _,
    ← matMul_zero_left _ _ _ _,← matMul_congr_left v m m one h.andE₂]

#print axioms prefixMap_column
#print axioms scalarHorner_monic
#print axioms prefixMap_first
#print axioms prefixMap_next

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
