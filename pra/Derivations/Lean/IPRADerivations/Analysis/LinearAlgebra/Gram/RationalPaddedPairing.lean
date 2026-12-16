import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSignedStack

/-! # Selecting the middle rows of a stacked constraint

Padding the multiplier with zero rows keeps only the desired
block in both summands of the symmetric pairing. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockTriangular (zeroMat matAdd subst_zeroMat subst_matAdd matMul_zero_right
  matMul_zero_left transpose_zeroMat transpose_vcatMat matMul_hcat_vcat matAdd_congr_matEq
  matAdd_zero_left matAdd_zero_right matEq_vcatMat)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B C D Q a b d e : PTm n}

def symPair (Q L b d : PTm n) :=
  matAdd (matMul (transpose Q b d) L d b d) (matMul (transpose L b d) Q d b d) d d

ipra_subst symPair [subst_matAdd,subst_matMul,subst_transpose]

private theorem expand (A B C D a b d : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (transpose (vcatMat A B a b d) (a+b) d) (vcatMat C D a b d) d (a+b) d)
      (matAdd (matMul (transpose A a d) C d a d) (matMul (transpose B b d) D d b d) d d) d d :=
  matEq_trans (matMul_congr_left _ d (a+b) d (transpose_vcatMat A B a b d))
    (matMul_hcat_vcat _ _ _ _ d a b d)

theorem symPair_top (A B C a b d : PTm n) :
    Γ ⊢[PRAAx] matEq (symPair (vcatMat A B a b d) (vcatMat C (zeroMat b d) a b d) (a+b) d)
      (symPair A C a d) d d := by
  refine matAdd_congr_matEq (matEq_trans (expand A B C _ a b d) ?_)
    (matEq_trans (expand C _ A B a b d) ?_)
  · exact matEq_trans (matAdd_congr_matEq (matEq_refl _ d d) (matMul_zero_right _ _ _ _))
      (matAdd_zero_right _ d d)
  have drop := matEq_trans (matMul_congr_left B d b d (transpose_zeroMat (Γ := Γ) b d))
    (matMul_zero_left _ _ _ _)
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ d d) drop) (matAdd_zero_right _ d d)

theorem symPair_bottom (A B D a b d : PTm n) :
    Γ ⊢[PRAAx] matEq (symPair (vcatMat A B a b d) (vcatMat (zeroMat a d) D a b d) (a+b) d)
      (symPair B D b d) d d := by
  refine matAdd_congr_matEq (matEq_trans (expand A B _ D a b d) ?_)
    (matEq_trans (expand _ D A B a b d) ?_)
  · exact matEq_trans (matAdd_congr_matEq (matMul_zero_right _ _ _ _) (matEq_refl _ d d))
      (matAdd_zero_left _ d d)
  have drop := matEq_trans (matMul_congr_left A d a d (transpose_zeroMat (Γ := Γ) a d))
    (matMul_zero_left _ _ _ _)
  exact matEq_trans (matAdd_congr_matEq drop (matEq_refl _ d d)) (matAdd_zero_left _ d d)

def padMiddle (C a b d e : PTm n) :=
  vcatMat (zeroMat a d) (vcatMat C (zeroMat b d) b b d) a e d

ipra_subst padMiddle [subst_vcatMat,subst_zeroMat]

theorem symPair_middle (A C a : PTm n)
    (rows : Γ ⊢[PRAAx] e ≐ b+b)
    (eq : Γ ⊢[PRAAx] matEq Q (vcatMat B D b b d) e d) :
    Γ ⊢[PRAAx] matEq (symPair (vcatMat A Q a e d) (padMiddle C a b d e) (a+e) d)
      (symPair B C b d) d d := by
  refine matEq_trans (symPair_bottom A Q _ a e d) ?_
  refine matEq_trans (matAdd_congr_matEq (matMul_congr_left _ d e d (transpose_congr_matEq eq))
    (matMul_congr_right _ d e d eq)) ?_
  ipra_rw [rows] using [subst_matEq,subst_matMul,subst_matAdd,subst_transpose]
  exact symPair_top B D C b b d

#print axioms symPair_middle

end LeanProofs.IPRA.Analysis.RationalMetricGraph
