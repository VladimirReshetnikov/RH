import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphDefect

/-! # Reading the constraint rows by pairing with the negative dual columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat matNeg matMul_zero_left transpose_zeroMat transpose_identityMat
  matAdd_comm matAdd_zero_left matAdd_congr_matEq)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (matMul_add_right matMul_neg_left)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_right matSub_congr_matEq matSub_self transpose_matNeg)
open RationalMetricPairing (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y J C G p h d r : PTm n}

private theorem vanish (L : PTm n)
    (ker : Γ ⊢[PRAAx] matEq (matMul X Y p d r) (zeroMat p r) p r) :
    Γ ⊢[PRAAx] matEq (matMul (transpose Y d r) (matMul (transpose X p d) L d p d) r d d)
      (zeroMat r d) r d := by
  have z := matEq_trans (matEq_symm (transpose_matMul X Y p d r))
    (matEq_trans (transpose_congr_matEq ker) (transpose_zeroMat p r))
  exact matEq_trans (matEq_symm (matMul_assoc _ _ L r d p d))
    (matEq_trans (matMul_congr_left L r p d z) (matMul_zero_left r p d L))

private theorem vanish_pairing (J : PTm n)
    (ker : Γ ⊢[PRAAx] matEq (matMul X Y p d r) (zeroMat p r) p r) :
    Γ ⊢[PRAAx] matEq (matMul (transpose Y d r) (pairing J X X p d) r d d)
      (zeroMat r d) r d :=
  matEq_trans (matMul_congr_right _ r d d (matMul_assoc _ J X d p p d))
    (vanish (matMul J X p p d) ker)

theorem constraint_pair (x : Coordinates n)
    (s : Γ ⊢[PRAAx] x.split x J C G p h d r)
    (pos : Γ ⊢[PRAAx] matEq (matMul x.pos Y p d r) (zeroMat p r) p r)
    (neg : Γ ⊢[PRAAx] matEq (matMul x.negPart Y h d r) (zeroMat h r) h r)
    (ker : Γ ⊢[PRAAx] matEq (matMul x.constraint Y r d r) (zeroMat r r) r r)
    (dual : Γ ⊢[PRAAx] matEq (matMul x.dual Y r d r) (identityMat r) r r) :
    Γ ⊢[PRAAx] matEq x.constraint (matMul (transpose (matNeg Y d r) d r) G r d d) r d := by
  let T := transpose Y d r
  have unit := matEq_trans (matEq_symm (transpose_matMul x.dual Y r d r))
    (matEq_trans (transpose_congr_matEq dual) (transpose_identityMat r))
  have read := matEq_trans (matEq_symm (matMul_assoc T _ x.constraint r d r d))
    (matEq_trans (matMul_congr_left x.constraint r r d unit) (matMul_id_left _ r d))
  have defect := matEq_trans (matMul_add_right T _ _ r d d)
    (matEq_trans (matAdd_congr_matEq (vanish x.dual ker) read) (matAdd_zero_left _ r d))
  have z := matEq_trans (matMul_congr_right T r d d (matEq_symm s))
    (matEq_trans (matMul_sub_right T _ _ r d d) (matEq_trans
      (matSub_congr_matEq (vanish_pairing J pos) (vanish_pairing C neg)) (matSub_self _ r d)))
  have cancel := matEq_trans (matAdd_comm x.constraint (matMul T G r d d) r d)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ r d) (matEq_symm defect))
      (matEq_trans (matEq_symm (matMul_add_right T G _ r d d)) z))
  exact matEq_trans (matEq_eq_matNeg_of_matAdd_zero cancel) (matEq_symm
    (matEq_trans (matMul_congr_left G r d d (transpose_matNeg Y d r)) (matMul_neg_left T G r d d)))

#print axioms constraint_pair

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
